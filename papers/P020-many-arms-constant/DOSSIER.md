# Dossier of P020-many-arms-constant, version 1

Refereed and versioned with `paper.tex`, never compiled into the PDF.

## Roadmap correspondence

- Items served: **C3** (from P001 `oq:many`, extends D19): "Does $\lim_{K\to\infty}V_K/\sqrt K$ exist, and is it
  larger than $\kappa\approx0.9025$?"
- Correspondence: $V_K$ is P001's value. `def:value` defines it through the local Gaussian minimax regret,
  which is P001's value on a box by `prop:u-local` (and `cor:four-c`). `thm:main`(i) answers both parts: **yes, the
  limit exists; yes, it is larger than $\kappa$**, with $0.9097\le v_\infty\le1.057$.
- Beyond the item:
  - `thm:main`(ii), `prop:profile`: for rewards in $[0,1]$, $R^\star_K(T)/\sqrt{KT}=\mathfrak c(T/K)+o(1)$ uniformly in $T\ge1$, with a
    continuous $\mathfrak c$, $\mathfrak c(\infty)=\frac12v_\infty$. So the order of the limits does not matter once $K,T/K\to\infty$;
  - `prop:short`: $R^\star_K(T)$ within $1/4$ for $T\le K/2-1$, and $\mathfrak c(r)=\sqrt r(1-r/2)$ on $[0,1/2]$;
  - `prop:profile`(v): $\mathfrak c$ is not monotone, its maximum is at a finite ratio;
  - `prop:gauss`: Gaussian rewards, a two-sided bound for every $K$ and $T$ with an additive error $K-1$;
  - `thm:commit`: policies that search, then commit, attain the profile at every horizon, with a polynomial (one-sided) rate in $K$;
  - `thm:structure`: $v_\infty$ is the supremum of the values of problems with finitely many unknown good arms in a known i.i.d.
    background; the number of good arms is polynomial in the inverse of the precision.
- What the paper does not give: the value of $v_\infty$ or of $\mathfrak c$ beyond $r=1/2$; a quantitative bound of
  $\mathfrak c(T/K)\sqrt{KT}-R^\star_K(T)$ from above for $T>K/2-1$; an explicit policy attaining the profile; anytime policies (C17 asks for
  the ratio $W_K/V_K$ for many arms: not treated).
- Acceptance criteria of the roadmap, one by one:
  1. model, class of algorithms, criterion: rewards in $[0,1]$ (`def:regret`), Gaussian rewards (`prop:gauss`, `def:value`); all policies that
     may depend on the horizon; minimax regret, all $T\ge1$, $K\to\infty$;
  2. closest known results with failed derivations: next section;
  3. an instance satisfying all hypotheses: `ex:instance`. K1 concerns the $\log T$ constant of a fixed problem, on
     which a minimax constant says nothing; no structure, so the product-class identity is not concerned;
  4. lower bounds: every policy (`thm:lower`, `lem:unitlower`, `lem:needletwo`, `prop:short`). Upper bounds: `def:stc` with `alg:stc`, `def:hide`,
     and the policy of `sec:app-short`; ties do not matter. The item does not mention computation;
  5. constants explicit ($0.9097$, $1.057$, `prop:short`); those of `prop:profile`(iii)-(iv), `thm:commit`, `thm:structure`(ii) are existential
     (universal, not computed), and the paper says that the exponents are tiny;
  6. "optimal" is never defined; "within 17%" pairs `thm:lower` and `thm:upper`, both for all policies of one class;
  7. not routine: see the attempts below;
  8. not a building block;
  9. only constants: D19 and C3 ask for them. Previous best: between $\kappa=0.9025$ and $2\sqrt2=2.83$ for the
     limits inferior and superior (P001 `thm:bounds`);
  10. not in the "not important" list.
- Conventions changed: the drifts are scaled by $\sqrt K$ (`def:risk`), declared in the Setting.

## Closest known

- **INC-P001, `thm:main`, `cor:examples`, `cor:u-gauss`** ($K$ fixed). *Attempt for `thm:main`(ii):* the upper bound holds for $T$ larger than a
  number that depends on $K$ (the core is a batched policy, the screening uses union bounds), so nothing follows when $T$ and $K$ grow
  together. `cor:u-gauss` is the lower bound of `prop:gauss`; its upper bound is not in P001.
- **INC-P001, `thm:bounds`** ($\kappa\lambda_K\sqrt{K-1}\le V_K\le2\sqrt2\sqrt K$). *Attempt:* it gives
  $\kappa\le\liminf\le\limsup\le2\sqrt2$ and no convergence. Its lower bound uses one hidden arm; its prior cannot give more
  than $\kappa$ (P001 `rem:many`: a breadth-first policy attains that Bayes risk). The upper bound holds for a generic policy.
- **INC-P001, `prop:four`(c)** ($V_K\le V_{K+1}$; reproved in one line as `lem:scale`(iii), on boxes). *Attempt:* monotonicity of $V_K$ gives only
  $v_N\ge\sqrt{K/N}\,v_K$, which is useless for $N\gg K$. Duplicating arms does not help either: an instance where each arm is
  copied $q$ times is easier, since the best arm is found $q$ times faster.
- **[BP13, Proposition 1 and Theorem 1]** (infinitely many Bernoulli arms, uniform prior: explore, then exploit one arm, is
  optimal at first order, $\sqrt{2n}$). *Attempt for `thm:commit`:* the prior is fixed and known, and a good arm of any quality
  is found by drawing enough arms; the argument computes the optimal threshold of that prior. With $K$ arbitrary means there is no
  prior to optimise against, and the number of good arms is unknown. It does not imply `thm:commit`, and conversely.
- **[BHJK20, Theorems 3.1-3.3, 4.1]** (Bayesian regret of order $\min(\sqrt T,K)$, prior with mass $\epsilon$ near $1$, $K$ and $T$ comparable).
  *Attempt for `thm:main`(ii) and `prop:short`:* rates up to logarithms, for a fixed prior with abundant good arms. In the worst case over $K$ arms
  ignoring arms costs a constant factor, and the regret is of order $\sqrt{KT}$, not $\sqrt T$. No implication in either direction.
- **[LS19, Theorem 6]** ($\sqrt{2KT}$, adversarial). Gives $2\sqrt2$ in our normalisation, by a bound on the information
  ratio which is not tight for many arms. It is the best bound we know for $\mathfrak c(r)$ when $r$ is larger than about $2.2$ and finite.
- **[LWKW26, Theorem 2 and Remark 2]** ($4.45$, then $1.51\sqrt{KT}+1.9K$ for Bernoulli rewards). In our normalisation the
  constant is $3.02$; valid for every $T\ge2K$, with explicit constants, which our joint result is not.
- **K37, [GKL16, Theorem 4]** (explore-then-commit loses a factor 2 for two arms, fixed gap, unknown). No contradiction: two things change, the
  criterion (worst case) and the number of arms. The paper says so, and that the worst case for $K$ fixed is not known to us.
  GKL16's remark on a loss $\sqrt{\log K}$ for $K>2$ concerns their policy UCB$^*$.
- **K126** (diffusion limit, Bayes risk at gaps of order $n^{-1/2}$), $K$ fixed. *Attempt:* it gives $V_K$ as the value of a control
  problem in dimension about $2K$; nothing passes to the limit in $K$.
- **K45, K38, K24** (MOSS and its variants): orders or large constants. MOSS is used as a black box in `def:hide` (AB09, Theorem 5).
- The papers on several optimal arms (arXiv 2609.38659, 2612.40129) give orders in $K$, $T$ and the number of optimal arms; no
  constant. Seen only in part, not cited.

## Sanity checks

- **One hidden arm.** $L(a,a',d,p)\to\frac2a(1-e^{-a^2/2})$ as $p\to0$, that is $\kappa$ at $a=a^\star$; for $d=1$ the numerical
  maximum of $L$ is $0.90251=\kappa$: a single decoy does not help in this bound.
- **Limit of the bound of `prop:profile`(ii)** for $p_0,p_1$ close to $1/2$ and $r\to\infty$: with $x=2(p_1-p_0)\sqrt r$ it tends to
  $\frac1x(1-e^{-x^2/2})$, whose maximum is $\kappa/2$, as it must. For $p_0\to0$, $p_1\to1$, $r\to0$ it is $\sqrt r$, the trivial upper bound.
- **`prop:short`, simulated** (`notebook/short_horizon.py`): 484 instances with $K\in\{22,60,200\}$; the only positive excesses over the upper bound are
  within the noise, at the instance with means $1$ and $0$ where the bounds are tight. That instance was rerun with $10^5$ runs: $74.28\pm0.20$ for an exact
  value $74.25$ and a bound $74.50$ ($K=200$, $T=99$). `lem:ballot`: four values of $\delta$ agree within $0.003$.
  A second agent computed the regret of the policy exactly (dynamic programming, $K\le16$): the upper bound always held.
- **Profile against policies** (`notebook/profile_bounds.py`): MOSS and KL-UCB++ stay above the lower bound at the $11$ ratios tried.
- **Limit of STC simulated independently** (`notebook/limit_process.py`): with one arm of height $M$, the maximum is $1.037$ at
  $M=1.5$; with six arms and a better one, $1.016$. Both are below $1.0562$, the certified maximum of $\Phi$ (the worst level $B$
  chosen by an adversary).
- **Finite version against the limit**: $K=3000$, $M=6.5$: $0.91\pm0.13$ and $1.03\pm0.16$ (two runs), limit $0.912$ (with $J=400$).
- **Consistency of the two bounds**: $0.9097<1.0565$; the two-configuration prior of `thm:lower` has, for the limiting search
  game, a numerical Bayes risk $0.914$, in between.
- **`def:commit` is not empty of content**: without the cap $\varepsilon$ every policy is committing (at its last pull); with $K$
  fixed and $\varepsilon\to0$ the constant tends to infinity.
- **`thm:structure` against `thm:lower`**: the prior of `thm:lower` is a hidden problem with $F=\delta_0$, $r=7$.
- **Equal drifts**: all risks are $0$. **Translation**: $z(F)$ is translated, $\rho$ is unchanged.
- **$M\to\infty$**: the risk of STC does not blow up, because slopes $y_l/2$ with $y_l$ up to $4\log K$ are used first; with a
  constant slope it would grow like a multiple of $\log M$.
- **K1, K2 and [Lean] entries**: no constraint on a minimax constant.
- The explicit instance satisfying the hypotheses: `ex:instance`.

## Weak points

1. `prop:hiding`, Steps 2 to 5, with `def:hide`: the order of the choices ($K$, $T$, $\varepsilon$; then, for each of the finitely many learned laws, $q$ and
   the large policy), and the identity between the play and world B, also for the arms that fail (corrected in this round). To be read first.
2. `prop:play`: `lem:exchange` and `lem:budget` (second moment by pairs of hidden arms); `lem:worldB` uses that $S_s^L$ depends on the slot $s$ only
   through its rewards before own time $L$.
3. `lem:background`: the average law of the real arms against the learned law, with errors polynomial in $\varepsilon$ and no union bound over the arms.
4. `lem:block`: the blocks with a small Gaussian noise ($\theta=\varepsilon^{12}$), and the exponents; $K\ge\varepsilon^{-10^6}$ is used with equality in case S
   ($K^{-1/8}\le\varepsilon^{25p}$, $p=5000$).
5. `prop:stc`, Step 4: the best arm is treated apart from the others, and the worst pair (last phase, level) is taken given its
   independence from the tests of the best arm; the discontinuity of $e(M)$ is absorbed by $\varepsilon_1$.
6. `lem:cert` and `lem:certlow` rely on `notebook/certificate.py` (decimal arithmetic, documented as correctly rounded) and on
   the bounds on a cell listed in the proof; to be recomputed by a referee (a few seconds).
7. The rates in $K$ are qualitative: the exponent of `prop:profile`(iv) is about $5\cdot10^{-7}$.

## Searches

All on 2027-01-01, excerpts of a web search unless stated.

- "exact constant minimax regret K-armed bandit sqrt(KT) as number of arms K tends to infinity limit exists": nothing on the limit.
- "many-armed bandit asymptotic minimax risk constant Gaussian diffusion limit": $K$ fixed only.
- "improved constant upper bound minimax regret stochastic bandits better than sqrt(2KT) rewards in [0,1] 2026": LWKW26.
- "search for a needle among many Brownian motions unknown drift sequential allocation minimax explore-then-commit": DET26, and
  arXiv 1201.1662 (quickest search over Brownian channels; not opened).
- "least favorable prior many-armed bandit Bayesian regret constant sqrt(KT) one good arm": nothing beyond orders.
- "limit as number of arms tends to infinity of minimax regret constant V_K / sqrt(K) Gaussian bandit, lower bound decoy arms,
  explore then commit many arms minimax constant": nothing on the limit, nor on decoys.
- "finding the best of many Brownian motions sequential search minimax regret number of arms infinity asymptotically optimal explicit
  constant sqrt(KT) 2025 2026 arXiv": DET26, Kat25 (simple regret, $K$ fixed), arXiv 2609.38659 and 2612.40129 (orders).

- (research round 1) "Bonald Proutière Two-target algorithms for infinite-armed bandits with Bernoulli rewards NIPS 2013 regret
  sqrt(2n)": BP13, then read (pp. 1-5).
- (research round 1) "least favorable configuration many-armed bandit finitely many good arms i.i.d. background explore-then-commit
  asymptotically minimax number of arms tends to infinity commitment without loss": GKL16, arXiv 2301.07243 (reservoir with a
  positive fraction of good arms), 2306.01995 (pure exploration); nothing on a worst case with finitely many good arms.
- (research round 1) "explore-then-commit asymptotically optimal large number of arms minimax regret constant exploration
  exploitation separation no loss many-armed bandit 2026 arXiv": arXiv 2609.38659, 2612.40129 (orders only), nothing on a sharp constant.
- (research round 2) one search on the joint limit of the minimax regret in $K$ and $T$ and its sharp constant: only orders (arXiv 2609.38659, 2612.40129,
  2608.17841, 2502.14379, 2003.01803; excerpts).
- (research round 2, for `prop:short`) "stochastic bandit minimax regret horizon smaller than number of arms T < K exact minimax regret Bernoulli play the winner
  finite horizon many arms" and "multi-armed bandit more arms than rounds worst-case regret exact constant T - T^2/(2K) lower bound one good arm
  deterministic rewards": no exact minimax regret for $T<K$; BHJK20 and the papers on several optimal arms again (excerpts). The lower bound is elementary and
  may be folklore; no source found.

## Reading notes

- INC-P001 (v8): main text (`prop:four`(b), `thm:main`, `thm:bounds`), Appendix B (`lem:embed`, `lem:g-bridge`), Appendix C (`lem:skor`), Appendix D (`prop:u-local`, `cor:four-c`, `cor:u-gauss`), Appendix E (proof of `thm:bounds`).
- AB09, AG12 (Section 1.2, Algorithm 2), GMS19 (including (6) and Appendix B.1), GMS20 (Section 3, (4)--(5) and Corollary 3), LS19, LWKW26 (including Section 5.2 and Remark 2), GKL16, MG17: through their notes in `literature/notes/` (parts recorded there).
- ACFS02, CBL06, BCZ97: cited only through read secondary sources (`GMS19` Appendix B.1, `LWKW26` Section 5.2, and `BP13`, as recorded in `literature/notes/`).
- BHJK20: arXiv v4, parts listed in `literature/notes/BHJK20.md` (statements; not the proofs).
- BP13: PDF of the proceedings, pp. 1-5; see `literature/notes/BP13.md`.
- DET26: see `literature/notes/DET26.md` (abstract, problem, statement of Theorem 6.4).
- arXiv 2610.21582 (model of presentation): organisation of the sections.
