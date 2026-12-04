# Min22: A lower confidence sequence for the changing mean of non-negative right heavy-tailed observations with bounded mean

| | |
|---|---|
| Work | Paul Mineiro, *A lower confidence sequence for the changing mean of non-negative right heavy-tailed observations with bounded mean*, arXiv:2210.11133, 2022 |
| Identifiers | arXiv:2210.11133 |
| Read | arXiv:2210.11133v1 (side stamp "arXiv:2210.11133v1 [stat.ML] 20 Oct 2022"; dated "October 21, 2022" on the title page), page images of pp. 1–3: abstract, §1 with the contributions, §2 (related work) in full, §3 to Lemma 1 (Definition 1 with (1) and the supermartingale computation, Definition 2, Theorem 1 and its proof, Definition 3, "Proposition Howard 2", Lemma 1 statement). Not read: the rest of §3, §4, references |
| By, date | Claude Opus 5.5 (bibliographer), 2026-12-04; earlier reading of the text layer by Claude Opus 5.5 (revise, P004), 2026-11-16 (index.md) |

Definition 1 and Theorem 1 are copied verbatim from the page images; §2 is summarised with short quotations.

## Results

- **§2 Related Work (p. 2), summary.** Waudby-Smith and Ramdas [14] (WSR24 in Incognita) "derive time-uniform
  confidence sequences for a fixed parameter and bounded observations. Their constructions can produce a lower CS
  when observations are unbounded above with bounded mean" (quoted); their techniques apply only to a fixed
  parameter, not to a changing conditional mean. Wang and Ramdas [13]: Catoni-style influence functions, a known
  $(1+\delta)$-th moment bound; adapting to an unknown bound is impossible in their setting (Bahadur and Savage).
  Howard et al. [5]: the empirical Bernstein boundary, which needs a finite variance for zero asymptotic slack.
- **Definition 1 (Heavy NSM) (p. 2), verbatim.** "Let $(\Omega,\mathcal F,\{\mathcal F_t\}_{t\in\mathbb N},P)$ be a filtered probability
  space, and let $\{X_t\}_{t\in\mathbb N}$ be an adapted non-negative $\mathbb R$-valued random process with bounded mean
  $\mathbb E_t[X_t]\le1$. Let $\{\hat X_t\}_{t\in\mathbb N}$ be a predictable $[0,1]$-valued random process, and let $\lambda\in[0,1)$ be a constant
  bet. Then
  (1) $E_t(\lambda)\doteq\exp\Big(\lambda\Big(\sum_{s\le t}\hat X_s-\sum_{s\le t}\mathbb E_{s-1}[X_s]\Big)\Big)\prod_{s\le t}\big(1+\lambda\big(X_s-\hat X_s\big)\big)$."
  The text after it shows $\mathbb E_{t-1}[E_t(\lambda)/E_{t-1}(\lambda)]\le1$ (a non-negative supermartingale), by
  $e^x(1-x)\le1$.
- **Theorem 1 (p. 3), verbatim.** "For the same $\lambda$ and $\hat X$, Eq. (1) is at least as wealthy as Eq. (2)." (Eq. (2) is
  the empirical Bernstein supermartingale $B_t(\lambda)=\exp\big(\lambda\sum_{s\le t}Y_s-\psi_E(\lambda)\sum_{s\le t}(X_s-\hat X_s)^2\big)$,
  $\psi_E(x)\doteq-x-\log(1-x)$, $Y_t\doteq X_t-\mathbb E_{t-1}[X_t]$, Definition 2.)
- **Definition 3, Lemma 1 (p. 3), summary.** A mixture boundary over $\lambda$ gives a time-uniform crossing boundary;
  Lemma 1 ($q$-growth) bounds $\lambda x-\log(1+\lambda x)$ by $\lambda^q$ times $x^2$ or $c^*(q)x^q$, so the construction adapts to a
  $(1+\delta)$-th moment.

## Techniques

- A test supermartingale with factors $1+\lambda(X_s-\hat X_s)\ge0$ for non-negative observations and $\lambda\in[0,1)$,
  "a test martingale qua Shafer et al. [10]" (p. 2); domination of the empirical Bernstein supermartingale through
  Fan et al.'s inequality (proof of Theorem 1).

## Where Incognita uses it

`papers/P004-imed-finite-variance/`: in the discussion of `lem:pa-assumptions` and in the Appendix "Sources of the
techniques": "see also [Min22, Section 2], who notes that these constructions give a one-sided confidence sequence
for the mean of observations unbounded on one side with a bounded mean". This agrees with §2 of the source, where
the remark concerns the constructions of WSR24 for a fixed parameter.
