# Dossier of P017-price-of-unknown-horizon, version 3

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
- Acceptance criteria of the roadmap, one by one:
  1. model, class of algorithms, criterion: `thm:main` (regular class, anytime policies as in `def:regret`,
     asymptotic constant of the worst-case regret, and a bound at every $T$);
  2. closest known results, with failed derivations: next section;
  3. an instance satisfying all hypotheses: `ex:instance`. The check against K1 concerns the
     problem-dependent $\log T$ constant, on which a minimax constant says nothing; the class is not structured;
  4. class for the lower bound: every policy, even one that knows $T$, judged on a window (`thm:lower`).
     Algorithms for the upper bounds: `def:policy` and `def:blockpolicy`, with ties, start and tests fixed, given a
     minimiser of the anytime game. The direction does not mention computation;
  5. constants: $V_K$ and $W_K$ are values of games, not explicit, and depend on $K$ only; the constant $C$ of
     `thm:attain` is existential and depends on $\varepsilon$, $K$ and the bounds of the class;
  6. "optimal" is never defined: the exact constant pairs `thm:lower` and `thm:attain` in one class;
  7. not routine: the known results give $V_K\le W_K$ and limit policies, never $W_K>V_K$;
  8. not a building block;
  9. only constants: C1 and D19 ask for them. Previous best: between $\bar\sigma V_K$ and
     $3.34\,\bar\sigma V_K$ (P001 and restarts); now $\bar\sigma W_K$, with $W_K>V_K$;
  10. C1 is a direction of the roadmap, not in its "not important" list.
- Conventions: the limit policies on $[0,\infty)$ and the risk at time $t$ are added to P001's
  definitions; for $t=1$ they coincide.

## Closest known

- **INC-P001, `thm:main`** (known horizon, constant $\bar\sigma V_K$). *Attempt to derive `thm:main`:*
  P001 applied at each horizon gives $\limsup\ge\bar\sigma V_K$ for an anytime policy, never more: it
  allows a different policy at each horizon. Its upper bound with restarts gives an anytime constant
  $\varphi^{5/2}V_K$ (`prop:value`(iii)), never $V_K$, nor $W_K$. Its policy screens during $\delta T$ rounds, which an
  anytime policy cannot do at every scale; `thm:attain` uses blocks on the clock of each arm instead.
- **[Adu26, Theorems 1 and 3, Corollary 1]** (two arms: every sequence of policies has a subsequence along which the
  score and allocation processes converge jointly, also under local alternatives; the regret at the horizon
  converges). The nearest result to `thm:lower`. *Attempt:* with bounded convergence it gives, for two arms, the
  convergence of the regrets at all times $u$, that is `lem:transfer`. The derivation stops there: it contains no game over
  times, so neither $W_K^\eta$ nor its limit $W_K$ (`prop:value`(ii)), no policy that attains $W_K$, and no comparison of $W_K$
  with $V_K$. The author states that the results extend to any fixed $K$, and the paper says so. `lem:transfer` has a proof for every
  $K$, and covers one-sided families and bounded perturbations.
- **K126 with [Adu25, Sections 2.4 and 5]** (diffusion limit: Bayes and minimax risk at a known horizon as the value of a
  control problem). *Attempt:* applied at each horizon it gives, as P001, the lower bound $\bar\sigma V_K$ and one optimal policy
  per horizon. Its equation is solved backwards from the known horizon; with a supremum over all
  horizons there is no terminal time to start from, and nothing compares the two values.
- **[HP23, Theorem 2]** (limit experiments with a fixed number of batches). *Attempt:* the policy may change at finitely
  many fixed times only, so it does not represent a policy that adapts at every round, nor a supremum over all times.
- **[LS14, Section 4.2, Theorem 3]** (two experts, adversarial losses: the supremum over the horizons of the regret divided by
  its fixed-horizon value is at least $\sqrt2$ for every algorithm). The first strict price of an unknown horizon that we
  found. *Attempt:* with full information the learner sees both losses at each round, so it does not choose the clock of the
  observations, and the lower bound is a strategy of the adversary. Here the rewards are stochastic, there is no
  adversary, and the obstruction is at the ties of the posterior means, which has no meaning there.
- **INC-P009, `thm:main`** (exponential families, bounds uniform over the instances: the coefficient of $\log\log T$ in the number of
  pulls of a bad arm is $-3/2$ for a known horizon and $-1/2$ for anytime policies). *Attempt:* the criterion is the second-order
  term at gaps for which the regret is logarithmic. At gaps of order $T^{-1/2}$, which decide the minimax constant, such
  expansions say nothing on the constant of $\sqrt T$. So it neither implies nor weakens `thm:main`.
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
- **[KK23, Lemma 3.1 and Corollary 3.10]** (two Bernoulli arms with means of sum 1: the myopic policy is minimax for every
  horizon; the constant of the pseudoregret is about $0.265$). It is the case where the price is 0, and it is consistent with
  `thm:strict`: there the two arms are always equally informative, and `lem:informative` has no analogue. *Attempt to derive
  `prop:known-average`:* the lemma is for Bernoulli rewards; a passage to the limit would give the values of the restricted game,
  and the direct proof in the limit game is shorter. The proposition is not claimed as a new idea: the paper credits the mechanism.
- **[BJK56], [Fel62], [Rod78]** (Bayesian setting: with known laws and an unknown assignment to the arms, the myopic policy is
  optimal for every number of rounds). **Not read**; described from [CLZ22, Section 1], and cited as "see also". They are the source of
  the idea of `prop:known-average`. *Attempt to derive `thm:main`:* these laws are known up to a permutation, so the average mean is
  known. This is the case without a price; it says nothing when the average is unknown.
- **K20-K24** (minimax and anytime algorithms; [DP16, Theorem 3], [GHMS22, Theorem 3]): orders and large
  constants. *Attempt:* a constant above $V_K$ in an upper bound says nothing on a lower bound.
- **K33 and K70** (anytime versus horizon-dependent robustness, [SA11, Theorem 3.3], which answers a conjecture of
  [AMS09, Section 1]): a separation for the upper tail of the regret, not for its expectation in the minimax sense.
  *Attempt:* the tail bounds are at a fixed instance as $T\to\infty$, and give no lower bound of order $\sqrt T$ that is uniform over
  the instances. The paper cites both.

Added in version 3, from the attribution audit (`catalogue/attribution/P017.md`):

- **[CB97, Theorem 4.6.3 and Appendix C]** (1997; prediction with expert advice): restarts with a guess multiplied by $c$. The factor
  $\sqrt{c(c-1)}/(\sqrt c-1)$ is least at $c=\varphi^2$, where it is $\varphi^{3/2}/(\varphi-1)=\varphi^{5/2}$ (the last equality is ours). It is the optimisation of
  `prop:value`(iii), before [EGKR11] and [BK18]; the quantity guessed is the loss of the best expert, not the time. *Attempt to derive `thm:main`:*
  it is an upper bound for one way to lose the knowledge of a parameter. It gives $\mathrm W_K\le\varphi^{5/2}\mathrm V_K$ with our proof, and no lower bound.
- **[MV94, Section 6]** (1994; $d$ independent Brownian arms with the same increasing reward function, discounted): the optimal strategy follows the leader, and
  $B_{T^*}(t)=\xi_t-\frac1dL_te$, stated without proof. This is (S1) of `def:spider` with $w=\frac1de$. The relations that determine $T^*$ are credited there to [Man87].
  **[EKK97, Section 8]** (1997): with different rewards, at most one excursion $S_i$ is positive at a time, and $\sum_iS_i$ is a reflecting Brownian motion by the Skorokhod
  problem, as in Step 4 of the proof of `lem:spider`. For two arms with $\nu_2(\alpha x)=\nu_1(x)$, $S_1-S_2$ is a skew Brownian motion, with unequal weights when $\alpha<1$.
  **[BZZ22, Theorem 2.1]** (arXiv 2022): a Walsh diffusion with $N$ legs and proportions $\alpha_i>0$ is a time change of independent reflecting diffusions, whose clocks solve
  $\sum_is_i=t$, $L^i(s_i)/\alpha_i=L^j(s_j)/\alpha_j$. *Attempt to derive `lem:spider`:* (i) to (iii) follow once the process is known to be a Walsh Brownian motion with the
  proportions $\pi_j$. None of the three sources says that (S1) and (S2) force this, with weights of any sign and an unknown orientation of the legs (Steps 1 to 3); nor do they have the
  payoff (iv). In these works the leader is the arm with the best index, for a discounted reward; they compare no policies at a tie, so `lem:optspider` and `thm:strict` do not follow.
- **[GW92]**, as reported by [Yu11, Section 1], and **[Yu11, Theorem 2, Corollary 2]**: at equal prior means, the arm with the smaller prior weight has the larger Gittins index (GW92:
  Bernoulli arms with Beta priors, normal arms with normal priors; Yu11: exponential families, and the value of the bandit). *Attempt to derive `lem:informative`:* the arms are independent there,
  while $\rho$ is only exchangeable and carried by $\sum_kg_k=0$; and a comparison of values says nothing on $\mathrm q_i$ and $\mathrm q_k$.
- **[Bat83]**, as reported by [KK23, Section 1, the text after Corollary 3.10 and Section 4]: for two Bernoulli arms with means of sum 1 and the uniform prior, the myopic policy is Bayes optimal and the
  leading term of the Bayesian pseudoregret is $.265\sqrt T$. This is the value of `prop:known-average`, divided by 2. **[FvZ70, abstract]**: the asymptotic minimax risk of two Bernoulli arms is between
  $0.265N^{1/2}$ and $0.376N^{1/2}$; the lower bound comes from the optimal symmetric strategy for $\alpha+\beta=1$. Neither considers an unknown horizon.

## Sanity checks

- $K=1$: no regret, both constants are $0$; `thm:strict` needs $K\ge2$.
- $\eta=1$: `thm:lower` with $W_K^1=V_K$ is the lower bound of P001.
- Scale: $c\cdot$rewards multiplies $\bar\sigma$ and both sides by $c$. The upper bound is homogeneous.
- The sign of $c$ in `lem:transfer`: for $c<0$ the lemma is false (erratum E1: unit-variance Gaussian laws, $s(z)=-z$, $c=-1$ would give a
  negative limit of nonnegative regrets). With $\varepsilon'\ge\bar\sigma$, where $c\ge\bar\sigma-\varepsilon'$ says nothing on the sign, `lem:local` now gives $c>0$.
  Case (b) with a law of infinite variance (rich, not regular): $c$ is finite for each $B$, and the bound holds.
- $n=1$ in `thm:upper`: $R_1\le\sum_k\Delta_k$, true.
- The argument of `thm:strict` must fail when the two arms are always equally informative (means of known
  sum): it does, at `lem:informative` (the dispersions are then equal). `prop:known-average` proves, for two arms with a known
  average mean, that the myopic policy is minimax at every horizon in the limit game.
- The common value in `prop:known-average` is $0.5298$ at $d=1.247$ (`notebook/known_average.py`, numerical integration; a simulation of the
  myopic policy gives $0.528$). Half of it, $0.2649$, is the constant of [KK23, Corollary 3.10], computed there by another route.
- It must also fail for a policy that is good at one time only: it does, because `lem:follow` then holds
  at $t=1$ only.
- `lem:informative` checked numerically on random exchangeable priors and random ties
  (`notebook/check_ties.py`, 4000 states, $K\le5$, no violation).
- `lem:spider`(iii)-(iv) checked by a simulation of a spider with three positive weights (proportions and payoff within
  the Monte Carlo error; script not kept); negative weights were not simulated by us.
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
5. The nodes made explicit in revision round 1 from the text of the earlier version: `lem:prior` (the limit prior, extracted along a
   subsequence, with `eq:nondeg`), `lem:affine`, `def:windows` and `lem:excursions`. Their content did not change.
6. `prop:known-average` is new as a node in revision round 2 (its argument was in the text of Section 7). No other result uses it.

## Searches

All on 2026-12-27, except the last item.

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
- Revision round 1: no new search; the sources named by the referee and the judge were opened on arXiv or at the author's page
  (next section). The referee's searches on the techniques of `lem:follow`, `lem:informative` (exchangeable prior), `lem:blowup` and
  `lem:optspider` found no source, which agrees with ours.
- Revision round 2: "Bradt Johnson Karlin 1956 ..." (two queries) and "Feldman 1962 \"Contributions to the two-armed bandit problem\"
  myopic": records of [BJK56] and [Fel62], and [CLZ22], which describes them. "symmetric two-armed Gaussian bandit known sum of means
  diffusion Brownian limit myopic policy minimax every horizon Bather 1983": [KK23] only; no statement in a Gaussian limit game.
- Version 3 (2027-01-01): the sources come from the 35 queries of the attribution audit (`catalogue/attribution/P017.md`). Three queries were added, to open them: "Mandelbaum Vanderbei
  "Brownian Bandits" pdf manuscript 1993 ..." (then the manuscript, on the page of R. J. Vanderbei); "Gittins Wang 1992 "The Learning Component of Dynamic Allocation Indices" abstract ..."
  (abstract only, which agrees with Yu11); "Fabius van Zwet 1970 "Some Remarks on the Two-Armed Bandit" abstract ... "0.265" "0.376" ..." (excerpts only, which agree with the abstract).

## Reading notes

- INC-P001 (version 7): Sections 2-7, Appendices A-C (statements and most proofs), F (statements).
  The numerical value $0.637$ of $V_2$ is not certified there, and is used here only in Section 9 and in
  sentences that say so.
- [HLPR20]: arXiv v2, pp. 1-9 (Sections 1, 2.1, 2.2). The proofs were not read.
- [BPY89]: pp. 275-279 (Section 1 and the start of Section 2).
- [CGJLMVW26]: the abstract, through a fetch tool.
- [LS14]: arXiv v2, Sections 1 to 4.2 (Theorems 2 and 3 as statements). The proofs were not read.
- [EGKR11]: arXiv v1, Section 3 (Theorem 5 as a statement and the remark after it).
- [BK18]: arXiv v1, Section 3.1 (practical considerations) and Corollary 10. [ACF02]: Section 2 (UCB2, Figure 2, Theorem 2 as a statement).
- [Yu11]: for version 3, arXiv v1, Section 1, Theorem 2 and Corollary 2 (statements), Section 8 (until version 2, the abstract page only).
- [Adu25], [Adu26] (v3; a version 4 of 22 December 2026 exists and was not read), [HP23], [Kol11], [Kol17], [Kol20], [SA11], [AMS09]:
  through the notes of `literature/`, not opened again.
- INC-P009 (version 2): Theorem 4.1 as a statement.
- [KK23]: arXiv v5, Section 1, Sections 3.1-3.2 with Corollary 3.10, Table 1. Its regret with the maximum inside the expectation has the
  constant $0.286$; its pseudoregret, which is the regret of this paper, has $0.265$. `tab:comparison` had the first one until round 2.
- [CLZ22]: arXiv v1, abstract and Section 1. [BJK56], [Fel62]: the pages of Project Euclid came back empty, not read. [Rod78]: not read.
- [Kol17a], [DS58], [Kie57], [Ste56], [Man87]: not read; cited as "see also" ([Kie57], [Ste56] and [Man87] from the source list of P001).
- [KS91], [RY99], [Kni71] are cited for textbook facts or for priority, not read in this session.
- For version 3 (2027-01-01), text layers: [CB97], author's copy, Section 4.6 from Lemma 4.6.1, the start and the end of Appendix C; [MV94], authors' manuscript, Section 6; [EKK97], authors' preprint, Section 8,
  (8.6) to (8.12) and (8.16) to (8.20), acknowledgements; [BZZ22], arXiv v4, the passages of Section 1 on bandits and on skew Brownian motion, Assumption 2.1, Theorem 2.1; [KK23], arXiv v5, Section 1 (the Bayesian setting and the list of advances), the text
  after Corollary 3.10, Section 4 (start). The printed versions of [MV94], [EKK97] and [BZZ22] were not compared.
- [FvZ70]: the abstract only, rebuilt from the index of OpenAlex. [GW92], [Bat83]: not read (no accessible text); cited as "see also", through [Yu11] and [KK23].

## Changes

**Version 3 (2027-01-01, revise, claude-opus-5-6, source correction).** It answers the attribution audit `catalogue/attribution/P017.md`. No definition, assumption, statement, proof, figure, open question, label, macro or
`\uses` changes. The changes are:

- `sec:setting`, after `prop:value`: the ratio $\varphi^2$ and the factor $\varphi^{5/2}$ credited to [CB97], before [EGKR11] and [BK18].
- `tab:comparison`, row "Two Bernoulli arms, means of sum 1": [Bat83] for the Bayesian value.
- `sec:strict`, after `prop:known-average`: the value $0.265$ credited to [Bat83] (through [KK23]) and [FvZ70]; this part is now a paragraph of its own.
- `sec:overview`, "Where the difficulty lies": [MV94] for the structure of the rewards near a tie.
- `sec:local-game`, after `def:spider`: a new paragraph on [MV94], [EKK97] and [BZZ22].
- `sec:attribution`: three rows changed (restarts, posterior dispersions, Brownian motion on rays); page breaks before the tables.
- `refs.bib`: Bat83, BZZ22, CB97, EKK97, FvZ70, GW92, MV94. Title block: the date and the footnote on the versions.

**Version 2 (2026-12-27, revise, claude-opus-5-6, erratum E1, found by `formalize-statements`).** A missing sign condition on the
constant $c$ of the local instances. No label is added or removed. Node by node:

- `lem:local`: the conclusion "a constant $c\ge\bar\sigma-\varepsilon'$" is now "a constant $c>0$ with $c\ge\bar\sigma-\varepsilon'$".
  Nothing else changes in the statement. The proof has a new first paragraph, which fixes
  $\sigma_0:=\max(\bar\sigma-\varepsilon'/2,\bar\sigma/2)$ and takes $\nu_0$ from `def:regular` for this $\sigma_0$. In case (b), the inequality on
  the quotient that defines $c$ is split into its two parts, and $B$ is fixed with $\int\iota_B^2\,d\nu_0>0$: this shows that
  $\int g_B^2\,d\nu_0>0$ (version 1 did not say why the quotient is defined) and that $c>0$. (a), (b), (c) and their proofs are unchanged.
- `lem:transfer`: the hypothesis "$\nu_0,D,s,c$ as in `lem:local`" now names $c>0$ and the laws $\nu^{(T,y)}$. In the proof, Step 4 displays
  $\max_i(c\,h_i)-c\,h_k=c(\max_ih_i-h_k)$ and says that it needs $c>0$. Steps 1 to 3 are unchanged.
- `thm:lower`, which uses both lemmas: statement and proof unchanged. The choice of $\varepsilon'$ needs no new condition, since
  `lem:local` gives $c>0$ for every $\varepsilon'>0$.
- `thm:main`, `thm:attain` and `thm:strict` and all other nodes: unchanged. No frozen statement is concerned.
- Not a node: the author footnote says what version 2 changes.
