# FDS18: Missing at random, a stochastic process perspective

| | |
|---|---|
| Work | D. Farewell, R. Daniel, S. Seaman, *Missing at random: a stochastic process perspective*, arXiv preprint, 2018 |
| Identifiers | arXiv:1801.06739 (v1, "20 Jan 2018" in the margin of p. 1; the title page is dated "October 9, 2018", as printed) |
| Read | arXiv:1801.06739v1 PDF (10 pages), page images of pp. 1–8: abstract, §1–§6 in full (the acknowledgement included); pp. 9–10 (references) not read |
| By, date | Claude Opus 5.5 (bibliographer), 2026-12-03. An earlier reading of the HTML through a fetch tool (revise P003, 2026-11-15) is recorded in `index.md`; the statements below are copied from the PDF |

## Results

### Setting (§2, §4.1–4.2)

- §2: a measurable space $(\Omega,\mathcal F)$; probability measures $P$, $Q$ "possibly indexed by a
  parameter $\theta$", all "dominated by a known reference measure $\nu$"; the observed data are a
  sub-$\sigma$-algebra $\mathcal D$ of $\mathcal F$; the observed-data likelihood is $\nu(\mathrm dP_\theta/\mathrm d\nu\mid\mathcal D)$.
- §3, definition: "$(P_\theta)$ and $(Q_\theta)$ are everywhere equivalent for inference about $\theta$ if, for all
  $\theta,\theta'$, $\frac{\nu(\frac{\mathrm dP_\theta}{\mathrm d\nu}\mid\mathcal D)}{\nu(\frac{\mathrm dP_{\theta'}}{\mathrm d\nu}\mid\mathcal D)}=\frac{\nu(\frac{\mathrm dQ_\theta}{\mathrm d\nu}\mid\mathcal D)}{\nu(\frac{\mathrm dQ_{\theta'}}{\mathrm d\nu}\mid\mathcal D)}$"; "equivalent on $A\in\mathcal D$"
  with the same identity multiplied by $A$.
- §4.1 (monotone case): "we let $Y=(Y_1,\ldots,Y_n)$ be random variables defined on $(\Omega,\mathcal F)$, the
  ranges of which may be any measurable spaces. We observe $Y_1,\ldots,Y_M$, where the random variable
  $M$ satisfies $0\le M\le n$"; $\mathcal Y_m=\sigma(Y_i:i\le m)$, $\mathcal M_m=\sigma(\{M\le i\}:i\le m)$,
  $\mathcal F_m=\mathcal Y_m\vee\mathcal M_m$, $\mathcal F=\mathcal F_n$; $M$ is an $(\mathcal M_m)$-stopping time and the observed data are the
  stopping-time $\sigma$-algebra "$\mathcal F_M=\{A\in\mathcal F:A\cap\{M\le m\}\in\mathcal F_m$ for all $m\}$".
- §4.2: "let $Q$ be any probability measure that dominates $P$, agrees with $P$ on $\mathcal Y$, but under which
  $Y$ and $M$ are in fact independent"; "Denote by $Q':\mathcal F\times\Omega\to[0,1]$ a regular conditional
  probability given $\mathcal M$ that satisfies $Q'(A,\omega)=Q(A\mid\mathcal M)(\omega)$." Then
  $\mathrm dP/\mathrm dQ'=\lambda$, the conditional density of $M$ given $\mathcal Y$ under $P$; "We deduce that $P$ and $Q'$
  are equivalent for inference if $\lambda$ is data-measurable and does not vary with $\theta$."

### Numbered results, verbatim

- **Lemma 1 (§3, p. 3).** "The families $(P_\theta)$ and $(Q_\theta)$ are equivalent on $A\in\mathcal D$ for inference about
  $\theta$ if $A\times\mathrm dP_\theta/\mathrm dQ_\theta$ is $\mathcal D$-measurable and does not vary with $\theta$. The families are everywhere
  equivalent if $\mathrm dP_\theta/\mathrm dQ_\theta$ is $\mathcal D$-measurable and does not vary with $\theta$."
- **§4.3 (p. 6), the monotone case (not numbered).** $\lambda=\lambda_M$ with $\lambda_m=P(M=m\mid\mathcal Y)$ is
  $\mathcal F_M$-measurable if $(\lambda_m)$ is adapted to $(\mathcal F_m)$, which (as $\mathcal Y\wedge\mathcal F_m=\mathcal Y_m$) requires
  "$P(M=m\mid\mathcal Y)=P(M=m\mid\mathcal Y_m)$ for every $m$", "equivalent to the everywhere version of missingness
  at random (Seaman et al., 2013)".
- **Theorem 1 (§5, p. 7), the non-monotone case.** Here $M$ is "a random subset of $\{1,\ldots,n\}$",
  $i\le m$ means $i\subseteq m$, $\mathcal Y_m=\sigma(Y_i:i\le m)$, $\mathcal M_m=\sigma(\{M\le i\}:i\le m)$, $\mathcal F_m=\mathcal Y_m\vee\mathcal M_m$
  ("a set-indexed filtration"), $\mathcal D=\mathcal F_M$ ("a stopping set sigma algebra"). "**Theorem 1** *Suppose
  $P(M=m\mid\mathcal Y)=P(M=m\mid\mathcal Y_m)$ for all $m$. Let $Q\gg P$ agree with $P$ on $\mathcal Y$ and, under $Q$, let $\mathcal Y$ and
  $\mathcal M$ be independent. Define $Q'$ from $Q$ as a regular conditional probability given $\mathcal M$, and let
  $\lambda_m=P(M=m\mid\mathcal Y)$. Then $\mathrm dP/\mathrm dQ'=\lambda=\lambda_M$ is $\mathcal F_M$-measurable.*" Proof (one paragraph):
  "identical to the monotone case: adaptedness of the process $(\lambda_m)$ to the filtration $(\mathcal F_m)$ and
  the fact that $M$ is an $(\mathcal F_m)$-stopping time".
- §4.4 "Realised MAR": the largest $A\in\mathcal D$ on which $A\lambda$ is $\mathcal D$-measurable; it contains $\{M=n\}$.
- §6 (p. 7), a remark, not a theorem: "The adaptedness condition is sufficient and nearly necessary: for
  a stopping time $M$, a random variable $\lambda$ is $\mathcal F_M$-measurable if and only if there exists an
  adapted stochastic process $(X_m)$ such that $\lambda=X_M$, so minimally $\lambda_M=X_M$ for some adapted
  process $(X_m)$." No converse theorem is stated.

## Techniques

- Ignorability reduced to the $\mathcal D$-measurability of a likelihood ratio $\mathrm dP/\mathrm dQ'$ (Lemma 1, §3).
- The observed data as a stopping-time (stopping-set) $\sigma$-algebra $\mathcal F_M$ (§4.1, §5), and
  missingness at random as the adaptedness of $\lambda_m=P(M=m\mid\mathcal Y)$ (§4.3, Theorem 1); §6 says the
  authors know of no earlier characterisation of missingness at random "as a measurability requirement
  and, in particular, as an adaptedness requirement". Set-indexed processes are credited to Molchanov
  (2006); the everywhere version of MAR to Seaman et al. (2013) (SGJC13).

## Where Incognita uses it

`papers/P003-transfer-setting/`: introduction (paragraph "Ignorability and missing data"), the remark
after the lemma on the source law (`lem:source-law`, "an instance of the ignorability of a
missing-at-random mechanism, which [FDS18, Theorem 1] state for finitely many variables"), and the
techniques table. The source agrees: Theorem 1 is stated for $Y=(Y_1,\ldots,Y_n)$, finitely many
variables, with $\mathcal D=\mathcal F_M$ a stopping-set $\sigma$-algebra; no independent randomisation appears.
