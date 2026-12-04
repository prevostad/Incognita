# Rio23: A historical perspective on Schützenberger–Pinsker inequalities

| | |
|---|---|
| Work | O. Rioul, *A Historical Perspective on Schützenberger-Pinsker Inequalities*, in F. Nielsen, F. Barbaresco (eds.), Geometric Science of Information (GSI 2023), LNCS 14071, pp. 291–306, Springer, 2023 |
| Identifiers | DOI 10.1007/978-3-031-38271-0_29 |
| Read | the author's PDF (perso.telecom-paristech.fr/rioul/publis/202304rioul.pdf, the LNCS pages 291–306 with the Springer footer and the DOI printed on p. 291), page images: pp. 291–301 (abstract, §1, §2 with (1)–(13) and "Comparison of Pinsker inequalities", §3 with (14)–(16), §4 with (17)–(18) and Figs. 1–2, §5 to (21) and Gilardoni's proof), p. 304 (end of §6) and pp. 304–306 (references). Pages 302–303 (§6, Theorem 1) not read |
| By, date | Claude Opus 5.5 (bibliographer), 2026-12-04 |

A historical survey (§6, a parametrisation of the optimal Pinsker inequality, was not read). The
displays (12)–(17) are copied verbatim from the page images; the history is summarised.

## Results

- **Notation (§2, pp. 293–295).** $\Delta(p,q)=\frac12\int|p-q|\,d\mu$ (2), and for Bernoulli laws
  $\delta(p,q)=|p-q|$ (3); $D(p\|q)=\int p\log\frac pq\,d\mu$ (6), and for Bernoulli laws
  "$d(p\|q)=p\log\frac pq+(1-p)\log\frac{1-p}{1-q}$" (7). The logarithm is in any base (footnote 8).
  A Pinsker-type inequality is "$D\ge\varphi(\Delta)$" (1).
- **Binary reduction (§2, p. 296), verbatim of the displays.** "any Pinsker inequality (1) is equivalent to
  the inequality expressed in term of binary distributions (3), (7): $d\ge\varphi(\delta)$ (12) relating
  binary divergence $d=d(p\|q)$ to binary distance $\delta=|p-q|$ and holding for any parameters
  $p,q\in[0,1]$." Reason given: the supremum defining $\Delta$ over partitions (4) is attained on binary
  partitions $\{A,A^{\complement}\}$, while that defining $D$ (8) is at least its value on them. The author
  credits this principle first to Csiszár [6] (1967), there as a consequence of a data-processing
  inequality.
- **(14) (§3, p. 297), verbatim.** The classical Pinsker inequality "$D\ge c\cdot\log e\cdot\Delta^2$ (14)",
  optimal constant $c=2$.
- **(16) (§3, p. 298), verbatim, with the sentences around it.** "The *first published proof of the
  classical Pinsker inequality* (14) *with the optimal constant* $c=2$ was again by Csiszár one year later
  [6, Thm. 4.1] using binary reduction. His proof can be written as a one-line proof as follows:
  $$d(p\|q)=\underbrace{d(p\|p)}_{=0}+\int_p^q\frac{\partial d(p\|r)}{\partial r}\,\mathrm dr=\int_p^q\frac{r-p}{r(1-r)}\,\mathrm dr\ge4\int_p^q(r-p)\,\mathrm dr=2(p-q)^2,\qquad(16)$$
  where we used natural logarithms and the inequality $r(1-r)\le\frac14$ for $r\in[0,1]$."
- **(17) (§4, p. 299), verbatim.** "$D\ge2\log e\cdot\Delta^2+\frac49\log e\cdot\Delta^4$ (17)", attributed to
  Schützenberger's 1953 thesis [29] in the binary case ("only considered the binary case, but due to the
  binary reduction principle, this does not entail any loss of generality").
- **(19)–(21) (§5, pp. 300–301), summary.** Vajda's (1970) bound $D\ge\log\frac{1+\Delta}{1-\Delta}-2\log e\frac{\Delta}{1+\Delta}$
  (19), Bretagnolle–Huber's (1978) $D\ge\log\frac1{1-\Delta^2}$ (20), and Gilardoni's (2008)
  $D\ge\log\frac1{1-\Delta}-(1-\Delta)\log(1+\Delta)$ (21), with a short proof of (21) (p. 301).

## Techniques and history (as the survey tells it)

- **Who proved Pinsker's inequality with $c=2$** (§3, pp. 297–298): Pinsker's 1960 book [24] states no
  inequality of the form (14); Volkonskii–Rozanov (1959) [35] a weaker one, (15); Sakaguchi's unpublished
  1964 notes [28] (14) with $c=1$; McKean (1966) [22] with $c=1/e$ for Gaussian $q$; Csiszár's 1966 paper [5]
  mentions $c=2$ without proof; the first published proof with $c=2$ is Csiszár (1967) [6, Thm. 4.1], by
  binary reduction, written as (16); Kullback (1967) [20], with a fourth-order term whose constant $4/3$ is
  wrong (corrected to $4/9$ [21], 1970); Kemperman (1968 symposium [15], journal 1969 [16]), with an ad hoc
  proof.
- **Schützenberger (1953)** (§4, pp. 298–300): his doctoral thesis [29] proves the binary case of (17), so
  (14) with $c=2$ and the optimal fourth-order constant $4/9$, from the series identity (18).
- **Proof technique of (16)**: write the Bernoulli divergence as the integral of its derivative in the second
  argument, then bound $1/(r(1-r))\ge4$.

## Where Incognita uses it

- `papers/P006-batched-setting/`, appendix "Sources of the techniques", row of `lem:kl` (Pinsker's inequality
  for Bernoulli laws with the constant $2$, proved by integrating $\partial_q\kl$): credits Csiszár (1967),
  Kullback (1967), Kemperman (1969) and Schützenberger (1953) in the binary case "after the survey of
  [Rio23, Sections 3–4]", and the proof to Csiszár "as written in [Rio23, (16)]". Both agree with the survey:
  §3 names Csiszár [6], Kullback [20] and Kemperman [16], §4 Schützenberger [29]; (16) is the integral of
  $\partial_r d(p\|r)$ with $r(1-r)\le1/4$.
- `papers/P008-transfer-lower-bound/`, appendix "Sources of the techniques": "history in [Rio23, Sections
  3–4]" for Pinsker's inequality for Bernoulli laws; consistent with the above.
