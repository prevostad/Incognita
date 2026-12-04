# Vov09: Superefficiency from the vantage point of computability

| | |
|---|---|
| Work | Vladimir Vovk, *Superefficiency from the Vantage Point of Computability*, Statistical Science 24(1), 73–86, 2009 |
| Identifiers | DOI 10.1214/09-STS279, arXiv:0808.2266 |
| Read | arXiv:0808.2266v2 (20 Oct 2009; the IMS electronic reprint, which "differs from the original in pagination and typographic detail"), page images of pp. 1–6: abstract, §1, §2 (§2.1–§2.5) in full, §3 to Corollary 3 (Assumption 1, Theorem 1, (3)–(8), Corollaries 1–3 and their proofs). Not read in this session: the proof of Theorem 1, §3.3 onwards, Appendices A–B |
| By, date | Claude Opus 5.5 (bibliographer), 2026-12-04; earlier reading of pp. 1–8 and 13–15 by Claude Opus 5.5 (owner's session, P009), 2026-11-30 (index.md) |

(1), (2), (5), Assumption 1, Theorem 1 and Corollary 2 are copied verbatim from the page images; §2 is a
historical review with no numbered result of its own, and is summarised.

## Results

- **§2 opening (p. 2), Hotelling's and Hodges's examples, verbatim formulas.** With $\hat\theta_n$ the maximum
  likelihood estimate for a scalar parameter $\theta$ from a sample of size $n$: the estimator identically equal to
  $\theta$, (1) $T_n:=\theta$, is "a point of superefficiency" at $\theta$ in the wide sense; Hodges's estimator
  "[Le Cam [26], Section 1, with a credit to Hodges (1951)]" is
  (2) $T_n:=\hat\theta_n$ if $|\hat\theta_n-\theta|\ge n^{-1/4}$, $T_n:=\theta$ if $|\hat\theta_n-\theta|<n^{-1/4}$.
- **§2.2 "Deprecation of the Evil" (p. 4), summary.** The second line of defence "was started by Le Cam's result that
  sets of points of superefficiency have Lebesgue measure zero" (short quotation). Its earliest version was announced
  without proof in the abstract of Le Cam's dissertation [25]; the dissertation [26] states and proves a stronger
  version (cf. [25], Theorem 2 and [26], Theorem 9) with a wrong proof (noticed by Wolfowitz [52]); corrected proofs
  by Le Cam [27] and Bahadur [3] (for asymptotically normal estimators), and Pfanzagl ([34], Theorem 2) without the
  asymptotic normality. Le Cam [26] claims the sets of points of superefficiency can be uncountable (an example with a
  different notion of superefficiency, Example 4 in [26]). Vovk does not restate the theorem in a formula in §2.
- **§2.1 and §2.3, summary.** §2.1: restricting the class of competing estimators (Fisher's "third proof", Rao,
  Kallianpur–Rao, Wolfowitz's weak uniform convergence, Lehmann's continuity of $v(\theta)$). §2.3: judging an
  estimator at $\theta$ by its performance on neighbourhoods (Le Cam [26], Theorems 13–14; Chernoff; Hájek's local
  asymptotic minimax theorem).
- **Setting of §3 (p. 5), summary.** Statistical models $\{P_{n,\theta}\mid\theta\in\Theta\}$ on $\Omega_n$, $\Theta$ an
  open interval of $\mathbb R$; the affinity (3) $\pi(P,Q):=\inf_E\max(P(E),Q(\Omega\setminus E))$; $I:\Theta\to(0,\infty)$
  continuous.
- **Assumption 1 (p. 5), verbatim.** "For any $\varepsilon>0$ and any $\theta\in\Theta$, there exist a positive integer
  $N$ and a neighborhood $O\subseteq\Theta$ of $\theta$ such that, for all $n\ge N$ and $\theta_1,\theta_2\in O$,
  (4) $\pi(P_{n,\theta_1},P_{n,\theta_2})\ge\Phi\Big(-\frac{|\theta_2-\theta_1|\sqrt{nI(\theta)}}2\Big)-\varepsilon$,
  where $\Phi$ is the $N(0,1)$ distribution function."
- **Theorem 1 (p. 5), verbatim.** "Suppose $\{T_n\}$ is a computable estimator for $\{P_{n,\theta}\}$ satisfying
  Assumption 1. For any $c>0$ and any noncomputable $\theta\in\Theta$,
  (5) $\limsup_{n\to\infty}P_{n,\theta}(|T_n-\theta|>cn^{-1/2})\ge\Phi(-c\sqrt{I(\theta)})$."
- **Corollary 2 (p. 6), verbatim.** "If $c>0$ and $\{T_n\}$ is an estimator for $\{P_{n,\theta}\}$, the inequality
  (8) $\limsup_{n\to\infty}P_{n,\theta}(|T_n-\theta|>cn^{-1/2})<\Phi(-c\sqrt{I(\theta)})$
  holds for at most countably many $\theta\in\Theta$. In particular, $\mathrm{ae}_\theta(T)>1$ for at most countably
  many $\theta$. In particular, if $(T_n-\theta)n^{1/2}$ weakly converges to $N(0,v(\theta))$ for all $\theta\in\Theta$,
  then $v(\theta)<1/I(\theta)$ holds for at most countably many $\theta$." (Under Assumption 1, as all three
  corollaries; $\mathrm{ae}_\theta(T)$ is the asymptotic efficiency (7).)

## Techniques

- Theorem 1: computability of the estimator (Appendix A); the proof of Corollary 2 relativises it to an oracle,
  and there are only countably many points computable with respect to a fixed oracle (p. 6). Appendix B gives a
  direct proof of countability without computability (not read).

## Where Incognita uses it

`papers/P009-regret-beyond-log/`: around `thm:sc` and in the Appendix "Sources of the techniques" (the form of a
pointwise lower bound outside a null set is that of Le Cam's theorem on superefficiency, "as reported by
[Vov09, Section 2]"; see also Vov09 for Hodges's estimator). The source agrees: §2.2 reports Le Cam's result
(Lebesgue-null sets of superefficiency) and its history; §2 contains no proof of it, so the argument of P009 is not
taken from Vov09.
