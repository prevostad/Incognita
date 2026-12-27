# Dossier of P017-price-of-unknown-horizon, version 1

Refereed and versioned with `paper.tex`, never compiled into the PDF.

## Roadmap correspondence

- Items served: **C1** (extends D19, D5): "For $K\ge2$ and a regular class $\mathcal C$, is there an
  anytime policy $\pi$ (not knowing $T$) with
  $\limsup_T\sup_{\nu\in\mathcal C^K}R_T(\pi,\nu)/\sqrt T=\bar\sigma V_K$?"
- Correspondence: the class is `def:regular` (P001, Definitions 2.3 and C.1), the regret `def:regret`,
  $V_K$ `def:risk`. `thm:main`(iii) answers C1 for $K=2$: **no**, for every regular class, and with a
  ratio $W_2/V_2>1$ that does not depend on the policy or the class. `thm:main`(i)-(ii) replace $V_K$ by
  the anytime value $W_K$, for every $K$: lower bound for every rich class, attained for Gaussian
  rewards of known variance.
- What the item asks that the paper does not give: the answer for $K\ge3$. The paper proves
  $W_K>V_K(H_M)$ for every $M$ (`thm:strict`(ii)), hence a negative answer whenever $V_K=V_K(H_M)$ for
  some $M$; it does not prove $W_K>V_K$. It does not give a policy that attains $\bar\sigma W_K$ for a
  class other than the Gaussian one. Both are said in the Scope paragraph of Section 4 and are open
  questions (`oq:K`, `oq:attain`).
- Acceptance criteria: the item has none beyond its question.
- Conventions: the limit policies on $[0,\infty)$ and the risk at time $t$ are added to P001's
  definitions; for $t=1$ they coincide.

## Closest known

- **INC-P001, `thm:main`** (known horizon, constant $\bar\sigma V_K$). *Attempt to derive `thm:main`:*
  P001 applied at each horizon gives $\limsup\ge\bar\sigma V_K$ for an anytime policy, never more: it
  allows a different policy at each horizon. Its upper bound with restarts gives an anytime constant
  $\varphi^{5/2}V_K$ (`prop:value`(iii)), never $V_K$. The strict inequality needs a new argument.
- **[HLPR20, Theorem 2.1]** (two experts, exact anytime constant $\gamma/2$ against $1/\sqrt{2\pi}$).
  *Attempt:* the lower bound there uses a random walk whose law does not depend on the learner; with
  bandit feedback the learner chooses the clock of the observations, and the state (difference of two
  observed losses) does not exist. Their optimal algorithm is found in closed form; here no explicit
  optimiser is known, even for a known horizon.
- **[CGJLMVW26]** (abstract read only; many experts, ratio tending to 1). No consequence for bandits.
- **[KK23, Lemma 3.1]** (two Bernoulli arms with means of sum 1: the myopic policy is minimax for every
  horizon). It is the case where the price is 0, and it is consistent with `thm:strict`: there one arm
  informs on the other, and `lem:commit` has no analogue, since the best arm is learned without being
  pulled.
- **K20-K24** (minimax and anytime algorithms; [DP16, Theorem 3], [GHMS22, Theorem 3]): orders and large
  constants. *Attempt:* a constant above $V_K$ in an upper bound says nothing on a lower bound.
- **K33** (anytime versus horizon-dependent robustness, [SA11, Theorem 3.3]): a separation for the upper
  tail of the regret, not for its expectation in the minimax sense. It does not imply a separation of
  the constants.

## Sanity checks

- $M=0$: $V_K(H_0)=0$ and `thm:strict`(ii) says $W_K>0$.
- $\eta=1$: `thm:lower` with $W_K^1=V_K$ is the lower bound of P001.
- Scale: $c\cdot$rewards multiplies $\bar\sigma$ and both sides by $c$. The upper bound is homogeneous.
- $n=1$ in `thm:upper`: $R_1\le\sum_k\Delta_k$, true.
- The argument of `thm:strict` must fail when a policy sees all arms (experts with stochastic losses,
  or means of known sum): it does, at `lem:commit`, Step 4, because arm 2 is then observed after time $s$.
- It must also fail for a policy that is good at one time only: it does, because `lem:myopic` then holds
  at $t=1$ only.
- The numerical worst case of the threshold rule ($0.69$ to $0.72$ up to $n=10^4$) is above $V_2\approx0.637$ and
  below $3.34\,V_2$, consistent with $V_2<W_2\le3.34\,V_2$.
- The example satisfying all hypotheses: `ex:instance` (Gaussian, variance 1, means in $[0,1]$).

## Weak points

1. `lem:two`, Steps 2-3: the order of the limits ($n\to\infty$ at fixed $\zeta$, then $\zeta\to0$, then
   $u_0\to0$), with $c_1$ independent of $n$ and $\zeta$, and the use of `lem:escape` to keep mass at
   gaps of order one when no least favourable prior is known to exist.
2. `lem:flat`: the identity $\mathbb E_Q[\ell_g\phi]=\mathbb E_Q[\Lambda_g\phi]$ for invariant $\phi$ and an
   invariant $Q$; it replaces a flat prior on the average of the means by an exact computation. All of
   Subsections E.2-E.4 rest on it.
3. `lem:fresh` and `thm:upper`, Step 2: independence of the unread parts of the arms given
   $\mathcal F_{\theta_n}$, when rewards of other arms have been read ahead of their clocks.

## Searches

All on 2026-12-27.

- "anytime vs fixed horizon minimax regret constant stochastic multi-armed bandit unknown horizon price
  exact constant sqrt(T)": orders only ([DP16], [BK18]).
- Harvey, Liaw, Perkins, Randhawa, two experts: [HLPR20].
- "two-armed Gaussian bandit unknown horizon minimax regret diffusion limit anytime strategy constant
  Bather Kolnogorov": Kolnogorov's papers on batches; "UCB Strategy for Batch Data Processing on an
  Unknown Horizon" (Springer; not read; from the search result, no anytime minimax constant).
- "price of not knowing the horizon bandits asymptotic minimax regret separation ...": arXiv 2609.27206
  ([CGJLMVW26]), arXiv 2206.00236; no separation for bandits.
- "Kobzar Kohn PDE two-armed bandit anytime ...": [KK23] only, symmetric case.
- "\"anytime\" \"minimax\" stochastic bandit constant ... Gaussian limit experiment diffusion": orders only.
- "Lai Leung \"sequential medical trials\" horizon unknown minimax regret ...": Lai, Levin, Robbins,
  Siegmund 1980 (known horizon), arXiv 1712.05547 (random horizon), arXiv 1812.09408 (rates); no constant.

## Reading notes

- INC-P001 (version 7): Sections 2-7, Appendices A-C (statements and most proofs), F (statements).
  The numerical value $0.637$ of $V_2$ is not certified there, and is used here only in Section 9 and in
  two sentences that say so.
- [HLPR20]: arXiv v2, pp. 1-9 (Sections 1, 2.1, 2.2). The proofs were not read.
- [CGJLMVW26]: the abstract, through a fetch tool.
- [KS91], [RY99], [Kni71] are cited for textbook facts or for priority, not read in this session.
