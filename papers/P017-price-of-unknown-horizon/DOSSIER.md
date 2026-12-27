# Dossier of P017-price-of-unknown-horizon, version 1

Refereed and versioned with `paper.tex`, never compiled into the PDF.

## Roadmap correspondence

- Items served: **C1** (extends D19, D5): "For $K\ge2$ and a regular class $\mathcal C$, is there an
  anytime policy $\pi$ (not knowing $T$) with
  $\limsup_T\sup_{\nu\in\mathcal C^K}R_T(\pi,\nu)/\sqrt T=\bar\sigma V_K$?"
- Correspondence: the class is `def:regular` (P001, Definitions 2.3 and C.1), the regret `def:regret`,
  $V_K$ `def:risk`. `thm:main`(iii) answers C1: **no**, for every $K\ge2$ and every regular class, with a
  ratio $W_K/V_K>1$ that depends neither on the policy nor on the class. `thm:main`(i)-(ii) give the
  constant that replaces $V_K$: the infimum over anytime policies is exactly $\bar\sigma W_K$, for every
  regular class (`thm:lower`, `thm:attain`).
- What the paper does not give: a certified value of $W_K-V_K$; a policy with constant exactly
  $\bar\sigma W_K$ outside the Gaussian case (`thm:attain` has $+\varepsilon$; `oq:attain`); the behaviour
  of $W_K/V_K$ for many arms (`oq:K`); an explicit optimal policy (`prop:selfsimilar` gives its
  symmetries only).
- Acceptance criteria: the item has none beyond its question.
- Conventions: the limit policies on $[0,\infty)$ and the risk at time $t$ are added to P001's
  definitions; for $t=1$ they coincide.

## Closest known

- **INC-P001, `thm:main`** (known horizon, constant $\bar\sigma V_K$). *Attempt to derive `thm:main`:*
  P001 applied at each horizon gives $\limsup\ge\bar\sigma V_K$ for an anytime policy, never more: it
  allows a different policy at each horizon. Its upper bound with restarts gives an anytime constant
  $\varphi^{5/2}V_K$ (`prop:value`(iii)), never $V_K$, nor $W_K$. Its policy screens during $\delta T$ rounds, which an
  anytime policy cannot do at every scale; `thm:attain` uses blocks on the clock of each arm instead.
- **[HLPR20, Theorem 2.1]** (two experts, exact anytime constant $\gamma/2$ against $1/\sqrt{2\pi}$).
  *Attempt:* the lower bound there uses a random walk whose law does not depend on the learner; with
  bandit feedback the learner chooses the clock of the observations, and the state (difference of two
  observed losses) does not exist. Their optimal algorithm is found in closed form; here no explicit
  optimiser is known, even for a known horizon.
- **[Kol17a]** (Kolnogorov, two Gaussian arms, "indefinite control horizon"): **not read**, the site of the
  publisher refused access (403) to the abstract and to the PDF. From the summaries of a web search, the
  horizon is random with a law known in advance, and the minimax risk is computed by a recursion.
  *Attempt, on this description:* a policy that knows the law of the horizon minimises one average over
  horizons, so it gives neither a bound that holds at all times nor a comparison of $W_K$ with $V_K$.
  The paper cites it as "see also" only.
- **[CGJLMVW26]** (abstract read only; many experts, ratio tending to 1). No consequence for bandits.
- **[KK23, Lemma 3.1]** (two Bernoulli arms with means of sum 1: the myopic policy is minimax for every
  horizon). It is the case where the price is 0, and it is consistent with `thm:strict`: there the two arms are
  always equally informative, and `lem:informative` has no analogue.
- **K20-K24** (minimax and anytime algorithms; [DP16, Theorem 3], [GHMS22, Theorem 3]): orders and large
  constants. *Attempt:* a constant above $V_K$ in an upper bound says nothing on a lower bound.
- **K33** (anytime versus horizon-dependent robustness, [SA11, Theorem 3.3]): a separation for the upper
  tail of the regret, not for its expectation in the minimax sense. It does not imply a separation of
  the constants.

## Sanity checks

- $K=1$: no regret, both constants are $0$; `thm:strict` needs $K\ge2$.
- $\eta=1$: `thm:lower` with $W_K^1=V_K$ is the lower bound of P001.
- Scale: $c\cdot$rewards multiplies $\bar\sigma$ and both sides by $c$. The upper bound is homogeneous.
- $n=1$ in `thm:upper`: $R_1\le\sum_k\Delta_k$, true.
- The argument of `thm:strict` must fail when the two arms are always equally informative (means of known
  sum): it does, at `lem:informative` (the dispersions are then equal).
- It must also fail for a policy that is good at one time only: it does, because `lem:follow` then holds
  at $t=1$ only.
- `lem:informative` checked numerically on random exchangeable priors and random ties
  (`notebook/check_ties.py`, 4000 states, $K\le5$, no violation).
- `lem:spider`(iii)-(iv) checked by a simulation of a spider with three positive weights (proportions and payoff within
  the Monte Carlo error; script not kept); negative weights were not simulated.
- A law with variance $0$ in `thm:attain`: the noise of `def:virtual` gives the block a density.
- The numerical worst case of the threshold rule ($0.69$ to $0.72$ up to $n=10^4$) is above $V_2\approx0.637$ and
  below $3.34\,V_2$. The window game (`notebook/window_game.py`) gives $W_2^\eta/V_2$ about $1.04$, $1.06$, $1.06$ for
  $\eta=10^{-1},10^{-2},10^{-3}$ at step $0.02$, increasing when $\eta$ decreases as `prop:value`(ii) says.
- The example satisfying all hypotheses: `ex:instance` (three Bernoulli arms).

## Weak points

1. `lem:optspider`, Step 2: the test policy "pull arm $l$, follow it while it leads, restart", with the lower bound on
   the payoff after its return to the tie, and Step 3, the algebra that excludes negative weights.
2. `lem:minimal` with the final proof of `thm:strict`: the choice of a tie set of minimal cardinal, the
   claim that all ties near $s_0$ are then full, and the passage to the limit of the excursions.
3. `lem:window` and `lem:blowup`: $n\to\infty$ at a fixed window, with a limit prior that may lose mass, then the window
   shrinks; the error $C\zeta^3Q(F)$ against a payoff of order $\zeta^{3/2}Q(F)$.
4. `lem:run` with `lem:virtual`: a one-sided domination of densities, multiplied over a random number of blocks, and
   the independence of a run from the tests that stop it.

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
- Research round 1: "Kolnogorov \"Minimax Normal Two-Armed Bandit with Indefinite Control Horizon\"" and
  "... \"random horizon\" minimax risk prior distribution of horizon known ...": [Kol17a]; no result with an unknown
  or adversarial horizon. "Barlow Pitman Yor \"On Walsh's Brownian motions\"": [BPY89]. "Markov-Kakutani ...
  \"V.10.6\"": the theorem number of [DS58], from citing works.

## Reading notes

- INC-P001 (version 7): Sections 2-7, Appendices A-C (statements and most proofs), F (statements).
  The numerical value $0.637$ of $V_2$ is not certified there, and is used here only in Section 9 and in
  sentences that say so.
- [HLPR20]: arXiv v2, pp. 1-9 (Sections 1, 2.1, 2.2). The proofs were not read.
- [BPY89]: pp. 275-279 (Section 1 and the start of Section 2).
- [CGJLMVW26]: the abstract, through a fetch tool.
- [Kol17a], [DS58]: not read; cited as "see also".
- [KS91], [RY99], [Kni71] are cited for textbook facts or for priority, not read in this session.
