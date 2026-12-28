# Dossier of P001-minimax-constant, version 8

Refereed and versioned with `paper.tex`, never compiled into the PDF: what the referees and the
owner need and the reader does not. It changes only with a new version of `paper.tex` after
acceptance. Private KNOWN entries are cited by id only, never quoted.

A paper of the owner (Adrien Prevost), converted to the library's format on 2026-11-14. This dossier
was created in revision round 3 (2026-11-16, Claude Opus 5.5, role `revise`), from the process
sections that the earlier versions printed in `paper.tex` (the paragraph "Roadmap items", Section 3
"Closest known", Sections 11 "Sanity checks" and 12 "Weak points", the paragraph "Searches" of the
attribution section, and the reading admissions of the related work).

## Roadmap correspondence

- Items served (`directions` of META.toml): **D19** of StochasticBandits (the constant of the
  minimax regret, and a policy that attains it).
  - **(a)** "does $R^\star_{K,\mathcal D}(T)/\sqrt T$ converge as $T\to\infty$ for fixed $K$, and to
    which constant": answered by `thm:main`, for every $K\ge2$ and every regular class
    (`def:regular`), which includes the three models of D19 (Bernoulli laws, $\mathcal P[0,1]$,
    Gaussian laws of variance at most 1 with means in a bounded interval; `cor:examples`). The limit
    is $\bar\sigma V_K$, with $V_K$ the value of a Gaussian game (`def:risk`), characterized four
    ways (`prop:four`, `cor:four-c`); it depends on the model only through $\bar\sigma$.
  - **(b)** "is the constant attained by an explicit policy, horizon-dependent or anytime, defined by
    its formula with its cost per round": the horizon-dependent policy Screen-Core (`def:sc`, with
    its cost per round in the paragraph after it) attains $\bar\sigma V_K+\varepsilon$ for every
    $\varepsilon>0$ (`thm:main`(ii), `thm:u-upper`). Its core is a near-optimal batched policy of
    the limit game, which exists for every $K$ (`prop:four`(b)) but is computed only for $K=2$
    (approximately; `def:opt2` is a heuristic without guarantee). No anytime policy (`oq:anytime`).
  - **(c)** "bounds on the constant for every $K$ that improve the known ones, and its order in
    $K$": `thm:bounds`, $\kappa\lambda_K\sqrt{K-1}\le V_K\le2\sqrt2\sqrt K$; the lower bound is
    non-asymptotic for Gaussian rewards and improves the Gaussian constants of [LS, Theorem 15.2]
    and [LS, Exercise 15.2] for every $K$, and the Bernoulli constant $0.2730\sqrt K$ reported in
    [LWKW26, Section 5.2] for [CBL06, Theorem 6.11] for $K\ge3$ only. The upper bound is the
    published $\sqrt{2KT}$ [LS19, Theorem 6]. Order $\sqrt K$, up to the factors $0.9025$ and
    $2\sqrt2$. For two arms the proved bounds are those of `thm:bounds`, $0.2256\le V_2\le4$;
    Remark `prop:K2` (numerical evidence under (H$_{\rm fp}$), not a result since version 3) would
    sharpen slightly Bather's and Vogel's asymptotic bounds.
- What the items ask that the paper does not give: an explicit core for $K\ge3$ (the core is
  existential); an anytime policy; the value of $V_K$ for $K\ge3$; certified (interval-arithmetic)
  bounds on $V_2$. The paper says these in words in the Scope paragraphs after `thm:main` and in its
  conclusion.
- Acceptance criteria of the roadmap, one by one:
  1. Model, class of algorithms, criterion: met. Regular classes (`def:regular`); horizon-dependent
     policies with external randomization (`def:regret` and the conventions of `sec:setting`);
     criterion $\lim_T R^\star/\sqrt T$ (`thm:main`), with non-asymptotic or eventual forms
     (`thm:lowEF`, `thm:u-upper`, `thm:bounds`).
  2. Closest known, with a derivation attempt: in this dossier, section Closest known.
  3. Sanity checks, one instance satisfying every hypothesis: section Sanity checks below, and the
     explicit example of `sec:examples` of the paper. The check against K1 (first-order
     problem-dependent constant) does not apply: the paper is about the worst case.
  4. Explicit class; algorithm by its formula, tie rule, cost per round: met (`def:sc` with the
     smallest-index tie rule for $i_0$, the fallback $N=0$, and its cost per round; `def:opt2` with
     its tie rule and cost). The core of Screen-Core is existential for $K\ge3$, declared in the
     paper.
  5. Constants explicit or existential: met (paragraph "Nature of the constants" after `thm:main`;
     remarks after `thm:bounds`; Remark `prop:K2` and the paragraph before it for two arms).
  6. "Optimal" never a definition: met (the title's "optimal constant" is the limit of the minimax
     regret, which is defined; `thm:main` pairs the lower and the upper bound).
  7. Not routine: met (the minimax theorem in the limit and the uniform transfer over all policies
     are each several pages).
  8. Building block: not applicable.
  9. Improvement of constants with previous best values: met, in `sec:related` (comparison table)
     and the remarks after `thm:bounds`; for two arms the proved bounds are those of `thm:bounds`,
     and Remark `prop:K2` is numerical evidence only.
  10. Not "unimportant on its own": met.
- Conventions of the roadmap changed: declared in the conventions paragraph of `sec:setting`
  (arms enumerated; rounds from 1; $\mu_k$, $\Delta_k$; horizon-dependent policies with external
  randomization; the new classes; limits stated with $\lim$ instead of eventual inequalities, with
  the eventual forms given by `thm:lowEF`, `thm:u-upper` and the non-asymptotic half of
  `thm:bounds`).

## Closest known

- **K20–K23** (KL-UCB++, KL-UCB-switch, ADA-UCB, MOTS/MOTS-J): minimax regret $O(\sqrt{KT})$ with
  constants ($76\sqrt{VKT}$, $23\sqrt{KT}$, a universal $C$, an $O(\cdot)$), together with
  asymptotic optimality on fixed instances. Same order as `thm:main`, larger or unspecified
  constants, and no lower bound with a matching constant. Derivation attempt: these give
  $\limsup R^\star/\sqrt T\le c$ for their constants, which are above $2\sqrt2\sqrt K\cdot\bar\sigma$;
  they say nothing about a limit. Fails: no lower bound with the same constant, no identification.
- **K24** (MOSS as tuned is not asymptotically optimal): problem-dependent, unrelated to the
  constant of the worst case.
- **K33** (anytime versus horizon-dependent): related to `oq:anytime`, under another criterion
  (tails), not to the constant.
- **K37** (explore-then-commit loses a factor 2, two Gaussian arms): problem-dependent; unrelated.
- **The published bounds** (direction D19's list, checked): $\frac1{20}\sqrt{KT}$ for rewards in
  $[0,1]$ ([ACFS02, Theorem 5.1], not read; re-proved in [GMS19, Appendix B.1], read, where the
  constant is reported), $\frac1{27}\sqrt{(K-1)T}$ and $\frac18\sqrt{KT}$ for Gaussian rewards
  [LS, Theorem 15.2, Exercise 15.2], $>0.1365\sqrt{KT}$ for Bernoulli rewards ([CBL06, Theorem 6.11]
  through [LWKW26, Section 5.2]), and the upper bounds $49\sqrt{KT}$ [AB09, Theorem 5],
  $\sqrt{2KT}$ [LS19, Theorem 6], $\sqrt{2KT}+48K$ [ZL19, Theorem 11]. Derivation attempt: they
  bracket $R^\star/\sqrt{KT}$ between constants that differ by a factor larger than 28 for rewards
  in $[0,1]$; no limit follows. `thm:bounds` is consistent with them (in the normalization of
  [LS, Theorem 15.2], $\kappa\lambda_K\ge\frac1{27}$; for rewards in $[0,1]$ the upper bound
  $\frac12V_K\le\sqrt{2K}$ is the constant of [LS19]).
- **Two arms: Vogel, Fabius–van Zwet, Bather.** The order $\sqrt N$ [Vog60] and the asymptotic
  bounds $0.612\le V_2\le0.752$ (Bather's lower bound and Vogel's upper bound, as quoted in
  [KNS17, Theorem 1] and [Kol17, (3)]; the originals Bat83 and Vog60 were not read), and
  $0.53\le V_2\le0.752$ from [FvZ70, abstract]. No limit; they bracket $V_2$.
- **Two arms: Kolnogorov.** Reading notes (Russian originals through an extraction tool, to be
  checked against the page images; see Reading notes below):
  - [Kol17] proves the batched Bayes recursion in the state $(U,n_1,n_2)$ and its invariant form
    (Theorems 1 and 2), takes "minimax = Bayes" from "the main theorem of the theory of games" (its
    (5)), derives the limiting equation (26)–(27) formally, assuming continuous partial
    derivatives, and states the limit $\lim N^{-1/2}R^M_N=\sup_\varrho r(\varrho;0,0,0)$ (its (21))
    in Theorem 3, which "is given without proof"; numerically $\approx0.637$ at $d\approx1.57$.
  - [Kol12] bounds the normalized minimax risk on both sides (its Theorem 2), with "minimax = Bayes
    on the worst prior" taken from "the results of [8, 9], where the applicability of the main
    theorem of game theory was established", [8] being [Kol11] (see below); it states no limit.
  - [Kol14, Theorem 3] states the limit $\lim N^{-1/2}R^M_N(\Theta_N)=\sup_\varrho r(\varrho;0,0,0)$
    on the close set $\Theta_N=\{|m_1-m_2|\le2cN^{-1/2}\}$ and proves it in an appendix, starting
    from minimax = Bayes for the worst prior.
  - [Kol14a] gives Bayes risks and two lemmas "without proof"; no limit theorem. [Kol15] restates
    [Kol14]'s theorem, calls its values $0.634$, $0.637$ "preliminary", derives the limiting
    equation by "non-rigorous reasoning", and proves the threshold form of the Bayes strategy (its
    Theorem 2). [Kol16] recalls these results and proposes $\approx0.637$ (its (3)). [Kol20] says
    the existence of the limit "is established", takes the minimax theorem from game theory,
    derives the equation by "non-rigorous reasoning", and says a rigorous proof needs smoothness
    estimates that "have not yet been obtained"; its Theorem 6 is about the Bayes risk of a fixed
    prior; its Section 2 (Theorem 2, Corollary 1) reduces the two-arm minimax risk to close
    alternatives by an initial threshold stage.
  - [Kol11, Theorem 1]: the finite-horizon two-armed game on a compact parameter set has a value
    over all randomized strategies; see the section "Kolnogorov 2011" below (SC3.6).
  - Derivation attempt for $K=2$: combine minimax = Bayes at finite $N$ [Kol11, Theorem 1], the
    limit on close alternatives [Kol14, Theorem 3], and the reduction to close alternatives
    [Kol20, Theorem 2 and Corollary 1]. This may give the case $K=2$, unit-variance Gaussian, of
    `thm:main` (see "Kolnogorov 2011" below for the two caveats); it does not give $K\ge3$, other
    classes, the game in continuous time, or a policy for $K\ge3$. For $K\ge3$ nothing in this line gives a limit:
    [Kol25] (abstract read) derives recursions, a limiting equation and a three-armed numerical
    example, with the minimax theorem taken from game theory.
- **Diffusion asymptotics.** [Adu25] (arXiv v16, the Econometrica version) proves lower bounds on
  the minimax risk for the one-armed bandit (Section 5.4, (5.8), whose sharpness is "left for
  future research"; Section 6, (6.2)); its conclusion says that "for minimax risk, the paper only
  proves a lower bound" (Section 7); it works "under a minimax theorem" (Section 2.4), which v1 calls
  "an open question" in bandits (Section 2.3). [HP23, Theorem 2]: asymptotic representations with a
  fixed number of batches, no minimax regret; [HP23, Appendix B] (v1: Corollary 2 and the remark after it) has the
  Brownian bridge of `lem:g-bridge`, at fixed information times, without replacing a policy by a batched one. [KK23, Corollary 3.5]: leading-order minimax regret of
  the symmetric two-armed Bernoulli bandit (means summing to one), through the heat equation.
  Derivation attempt: [Adu25]'s lower bounds with the minimax theorem would give a lower bound for
  $K=2$ in a one-armed reduction; no upper bound, no $K\ge3$, and the minimax theorem is assumed.
  Fails at the minimax theorem in the limit (`prop:four`(a)) and at the uniform transfer over all
  policies (`thm:lowEF`, `thm:u-upper`).
- **Limits of arbitrary policies: [Adu26]** (arXiv v3, 2026; found by the attribution audit). For two arms and any sequence of
  policies, the score and allocation processes converge along a subsequence to Brownian motions read at the clocks of an
  allocation process (Definition 1, Lemma 1, Theorem 1), and the regret converges at each local alternative (Theorem 3).
  Derivation attempt for `thm:main`(i), $K=2$: take near-optimal policies on a finite set $H$ of local instances; the limit
  $(x,q)$ is a martingale with the brackets of `def:limit` for the filtration $\mathcal I_t$, to which it is adapted, so its
  law is a limit policy (Lemma 1 states the brackets; the zero cross-variation is in [MV94, proof of Theorem 2.7]). When the
  family of (R2) is on one side of $\nu_0$ only, translate $H$ first (`prop:four`(c)). Hence $\liminf\ge\sigma(\nu_0)V_2(H)$, `prop:four`(a)
  gives $\sup_HV_2(H)=V_2$ over finite sets, and $\nu_0$ varies so that $\sigma(\nu_0)\to\bar\sigma$. So the qualitative part of
  `thm:main`(i) follows for $K=2$, when the laws of (R2) satisfy the assumptions of Adu26, and for every $K$ if its
  assertion "our results extend to any fixed K" is right. Fails for: the rate and the uniformity over the policies
  (`thm:lowEF`, `prop:lowtilt`), the upper bound, `prop:four`(a) itself. Its proofs (App. A) and its v4 were not read.
- **Simple regret: [Kat25]** (arXiv v6, July 2026; found by the audit). The exact minimax constant of the simple regret for every
  $K$, as the value of a Gaussian game (Theorems 6.1–6.2, Corollary 6.3): the nearest analogue of `thm:main` and of
  Screen-Core. Derivation attempt: recommending an arm drawn from the pulls turns a policy with regret $R_T$ into a simple
  regret at most $R_T/T$, so Kat25's lower bound bounds $V_K$ from below by its own constant for the classes it covers.
  Fails for the rest: its constant is that of another loss, its strategy explores for the recommendation and its cumulative
  regret is not controlled, and its classes (one fixed exponential family per arm, variance bounded away from 0) do not contain the
  laws on $[0,1]$. The proofs of Theorems 6.1–6.2 were not read.
- **Batched limits: [CN23, Theorem 1].** Convergence in law of batched policies to a Gaussian sequential experiment, any $K$, fixed
  instance and known variances. With an integrability argument it would give `thm:u-transfer` at a fixed instance; not the
  uniformity in the instance and the variances, which `thm:u-upper` needs (random virtual instance).
- **Bernoulli rewards, two arms: [Kol20, Section 6], [Kol21, Section 5].** "Bernoulli risk at least the Gaussian one", by a
  derivation that assumes a smooth solution: one half of the universality at $K=2$, claimed and not proved.
- **Lower-bound technique.** [GMS19, (6)] (fundamental inequality); [GMS19, Appendix B.1] re-proves a
  distribution-free $\Omega(\sqrt{KT})$ bound by a single arm with few pulls and Pinsker, without a
  prior on the position and without convexity of kl. The uniform position of the good arm is that
  of [ACFS02, Theorem 5.1] (not read) and the average over the position is [LS, Exercise 15.2];
  averaging kl by joint convexity is [GMS20, Section 3, (4)–(5), Corollary 3]. No published proof
  found that combines these with an optimized height of the good arm. For two Gaussian arms, [BPR13, proof of Theorem 5]
  sums over the rounds a bound exponential in $t$, $\frac\Delta4\sum_{t\le T}e^{-t\Delta^2}$; its maximum over $\Delta$ is
  $\approx0.1595\sqrt T$ (our computation), against $\kappa\lambda_2\approx0.2256$. (The last inequality printed in that proof does not
  hold, see `literature/notes/BPR13.md`; the paper cites only the sum.)
- Library papers: P000 (BatchedBandits) and P002 (TransferBandits) do not concern the minimax
  constant; `depends_on = []`.

### Kolnogorov 2011 (SC3.6)

Read on 2026-11-16 (Russian original, Math-Net.ru at1708, through r.jina.ai and an extraction tool
that returns short quotations and paraphrases; note `literature/notes/Kol11.md`). What it proves:

- **Model and class.** Two arms, unit-variance Gaussian rewards, horizon $N$, loss the regret; the
  parameter set is a fixed compact set $\Theta=\{|m_1-m_2|\le2c_1,\ |m_1+m_2|\le2c_2\}$ ("the
  condition $c_2<\infty$ is needed for $\Theta$ to be compact"). The strategies are **all**
  randomized strategies (measurable functions of the history giving the probabilities of the arms);
  mixed strategies reduce to them. No batching, no forced initial stage.
- **Theorem 1** (verbatim in the note): the game has a value and both players have minimax
  strategies: a worst prior $\Lambda_0$ on $\Theta$ and a minimax mixed strategy $\mu_0$ with
  $\inf_\mu\sup_\Lambda L_N=L_N(\mu_0,\Lambda_0)=\sup_\Lambda\inf_\mu L_N$. So minimax = Bayes for the
  worst prior, at every finite $N$, on a compact $\Theta$.
- **Argument.** Compact metrics on the strategies and on $\Theta$ with $L_N$ uniformly continuous,
  then a general theorem on statistical games (Borovkov 1984, p. 129). Our reader's observation
  (not checked against the page images, and not the paper's): the proof says that the space of
  strategies, with a weighted $L^1$ distance, is compact because it is "bounded and complete", which
  does not follow in infinite dimension; the conclusion may still hold by another route (a weak
  topology on the strategies).
- **Other results.** Lemma 1: invariance of the Bayes risk under swapping the arms and shifting both
  means. Lemma 2: the Bayes risk is continuous and concave in the prior. Theorem 2: the worst prior
  may be taken asymptotically uniform in the common mean ($\kappa_a(u)\rho(v)$, $a\to\infty$).
  Theorem 3: the optimal strategy alternates the arms on the first two steps. Theorem 4: a recursion
  for the Bayes risk. No limit as $N\to\infty$ is stated.

**Consequence for the $K=2$ claim (SC3.6).** The earlier versions said that Theorem 1.1 "proves
Kolnogorov's claim" for two arms. With Kol11, the chain Kol11 Theorem 1 (minimax = Bayes at finite
$N$, all strategies, compact $\Theta$) + Kol14 Theorem 3 (the limit on the close alternatives
$\Theta_N=\{|m_1-m_2|\le2cN^{-1/2}\}$, proved in its appendix from minimax = Bayes) + Kol20 Section 2
(Theorem 2, Corollary 1: reduction to close alternatives) may already give the case $K=2$ of
Theorem 1.1 for unit-variance Gaussian rewards. Two caveats we could not resolve: Kol14's $\Theta_N$
does not bound $m_1+m_2$, while Kol11 needs a compact $\Theta$ (Kol11 Theorem 2 treats $a\to\infty$
only asymptotically); and the class of strategies. As the notes read them, $R^M_N(\Theta_N)$ in
Kol12 (Theorem 2) and Kol14 (Theorem 3) is the minimax risk over all strategies on $\Theta_N$; a
restricted class (an initial stage of $\varepsilon_0N$ pulls of each arm, then decisions on a grid
of step $1/N$) enters through the two sides of the sandwich (the lower side "due to the incomplete
control time", the upper side because "at the initial stage the control is not optimal"), and Kol12
invokes minimax = Bayes "including under the restrictions made on the class of strategies".
Whether the lower side applies minimax = Bayes to the restricted class or to all strategies could
not be determined from the pieces read (Kol11 Theorem 1 covers all strategies, but on a compact
$\Theta$).
The paper now says (Section 8, "Two arms") that, as far as we can tell, these papers give the
existence of the limit for $K=2$ and unit-variance Gaussian rewards, that we have not checked their
proofs, and that Theorem 1.1 differs by: every $K$; every regular class (Bernoulli included); the
identification of the limit as the value of a game in continuous time with a minimax theorem and a
lower bound uniform over all policies; and a policy attaining the constant. The claim "Theorem 1.1
proves Kolnogorov's claim" was removed from the introduction.

## Sanity checks

- *Two arms.* `thm:bounds` gives $\kappa\lambda_2\sqrt1\le V_2\le2\sqrt2\sqrt2=4$, with
  $\lambda_2=e^{-2\log2}=\frac14$, so $0.2256\le V_2\le4$ (the proved bounds); Remark `prop:K2`
  gives, under (H$_{\rm fp}$) and as numerical evidence, $0.6341\le V_2\le0.7478$, inside this range, and the numerical value $0.6373$ agrees with
  Kolnogorov's $0.637$ [Kol20].
- *The constant $\kappa$.* $u^\star\approx1.256431$ solves $e^u=1+2u$ ($e^{1.256431}\approx3.51286$ and
  $1+2\cdot1.256431=3.51286$), $a^\star=\sqrt{2u^\star}\approx1.585201$, and
  $\kappa=2a^\star/(1+a^{\star2})\approx3.170402/3.512862\approx0.902512$.
- *Published constants.* For rewards in $[0,1]$ ($\bar\sigma=\frac12$), the upper bound gives
  $\lim_TR^\star_K(T)/\sqrt T=\frac12V_K\le\sqrt{2K}$, the constant of [LS19, Theorem 6]; the lower
  bound $\kappa\lambda_K\sqrt{(K-1)T}$ exceeds $\frac1{27}\sqrt{(K-1)T}$ [LS, Theorem 15.2] and
  $\frac18\sqrt{KT}$ [LS, Exercise 15.2] for every $K\ge2$, since $\kappa\lambda_2\approx0.23>\frac1{27}$,
  $\kappa\lambda_2>\frac18\sqrt2\approx0.177$ and $\lambda_K\sqrt{(K-1)/K}$ increases with $K$. Against
  $0.2730\sqrt K$ (CBL06 through LWKW26): weaker for $K=2$ ($0.2256<0.386$), barely larger for $K=3$
  ($0.491>0.473$), larger for $K\ge4$, with ratio increasing to $\kappa/0.2730\approx3.31$. For two arms
  the asymptotic bounds $0.612\le V_2\le0.752$ of Bather and Vogel contain the interval of Remark
  `prop:K2`.
- *Scaling.* If every law of the class is scaled by $c>0$, the regret and $\bar\sigma$ are both
  multiplied by $c$: the limit $\bar\sigma V_K$ is consistent with this, and $V_K$ does not depend on
  the class.
- *Unbounded means.* Without the bound on the means, $R^\star=\infty$: this is why the classes
  $\mathcal C(a,b,\bar\sigma,\sigma_{\rm p})$ bound the means.
- *Degenerate cases.* $K=2$: above. Bernoulli rewards: $\bar\sigma=\frac12$ (`cor:examples`); the
  Bernoulli laws of mean at most $\frac12$ have their law of largest variance at the boundary, and
  the constant is unchanged by `prop:four`(c) (translation invariance). $T<K/\delta$: Screen-Core
  falls back to arm 1, which plays no role since `thm:u-upper` takes $T\ge2K/\delta$. Ties: the
  smallest-index rule for $i_0$; the bounds hold for every maximizer.
- Consistency with `[Lean]` entries of KNOWN.md: KNOWN.md of StochasticBandits has no `[Lean]` entry.
  With the roadmap's known values ($\frac1{20}$, $\frac1{27}$, $\sqrt{2KT}$, $49\sqrt{KT}$, and
  $[0.612,0.752]$ for two arms): consistent, as above.
- *The explicit example* (`sec:examples` of the paper): Gaussian rewards of variance 1 with means in
  $[0,1]$, $K=2$, $T=10^4$: the class is regular with $\bar\sigma=1$, $T\ge2u^\star$, and
  `thm:bounds` gives $R^\star_2(10^4)\ge0.2256\cdot100\approx22.6$, while `thm:main` gives
  $R^\star_2(T)/\sqrt T\to V_2$, with $V_2\in[0.2256,4]$ proved and $V_2\in[0.6341,0.7478]$ under
  (H$_{\rm fp}$), as numerical evidence.

## Weak points

The independent verifications (by AI agents) found no error; these are the steps where an error
would be the hardest to see, most doubtful first.

1. The two-armed appendix. Since version 3, the bounds $0.6341\le V_2\le0.7478$, computed in
   double precision with an a priori analysis of the floating-point errors (`rem:K2-fp`) but without
   interval arithmetic, are a remark (`prop:K2`, with `prop:K2-Lnum` and `prop:K2-Unum`), numerical
   evidence and not a result. What remains a result there is in exact arithmetic; its longest
   argument is `prop:K2-relax` (the block-revealing relaxation: the completed blocks form a lattice
   path driven by an information at least as large as the policy's), on which `prop:K2-Lexact`
   builds through `lem:K2-step`.
2. The identification of the value (appendix "The limit game"): the compactness of $\mathcal W$, the
   continuity of the risk, and the density of batched policies (`lem:g-compact`, `lem:g-cont`,
   `lem:g-dense`, `lem:g-bridge`), which use measurable selections and the Brownian-bridge argument.
   Since version 5, the step of `lem:g-step` to check first is (iii) of its Step 2,
   $C_k(S_j)\le q_{jk}$ for all the arms at once (the discrete policy has already observed what the
   limit policy sees before $S_j$), then the filtration of its Step 4. (The clocks were written
   $\theta_k$ before revision round 1 of #361.)
   The minimax step (`prop:four`(a)) now uses Sion's theorem as proved in Mathlib
   (`Sion.minimax'`), with the topologies chosen in its proof.
3. The transfer of the lower bound (`thm:lowEF`): the Skorokhod embedding of each arm's rewards and
   the uniformity of the $O(T^{-1/4})$ error over all policies.

## Searches

- Conversion of 2026-11-14: no web search.
- Revision of 2026-11-15 (round 1): the searches of the scope referee of the first round (run on
  2026-11-14, recorded in its report on pull request #22), among them: "minimax regret constant
  two-armed bandit 0.637"; "Kolnogorov Gaussian two-armed bandit limiting description minimax
  risk"; "Kolnogorov Gaussian multi-armed bandit minimax risk limiting description K arms
  worst-case prior"; "Bernoulli two-armed bandit asymptotic minimax regret constant sqrt(N) Vogel
  Fabius van Zwet value"; "Lattimore Szepesvári "Theorem 15.2" minimax lower bound "1/27"
  sqrt((k-1)n) Gaussian"; "Lattimore Szepesvari minimax regret stochastic bandit equals sup over
  priors finitely supported priors"; "continuous-time multi-armed bandit weak formulation martingale
  problem allocation compact convex set of strategies minimax"; "Mandelbaum 1987 continuous
  multi-armed bandits multiparameter processes"; "Kiefer 1957 Invariance, minimax sequential
  estimation, and continuous time processes Hunt-Stein sequential amenable group"; "Stein 1956
  efficient nonparametric testing and estimation least favorable one-dimensional subfamily hardest
  parametric submodel"; "Hall 1969 embedding submartingales in Wiener processes with drift";
  "Skorokhod embedding multi-armed bandit embed rewards in Brownian motion regret lower bound
  diffusion" (no bandit use found); "sequential experiment Brownian motion drift Brownian bridge
  between observation times independent of drift discrete monitoring approximation continuous-time
  policy" (nothing found); "bandit algorithm add independent Gaussian noise to rewards to equalize
  variances" (nothing found for bandits); "two-armed bandit relaxation reveal block outcomes lower
  bound Bayes risk batched recursion semiconcave value function numerical certificate" (no
  block-revealing source); "sharp constant minimax regret lower bound K-armed bandit large K
  sqrt(KT) constant optimized gap uniform random best arm Gaussian" (loose constants only).
  Crossref bibliographic queries for Kie57, Hal69, Man87, EKNJ87, Ste56, and searches by title, on
  arXiv, Crossref, OpenAlex, Math-Net.ru and the publishers' pages, for each work read.
- Revision of 2026-11-15 (round 2): the searches of the scope referee of round 2 (recorded in its
  report); lookups by identifier: Crossref and Math-Net.ru for Kol12, Kol14, Kol15 (Math-Net.ru ids
  at3793, at14162, at14258), the INASE library for Kol14a, Crossref for Sio58 and CBL06; arXiv
  2609.22690 (LWKW26); the COLT 2009 proceedings site for AB09; for Fan53, PNAS, PMC, Europe PMC,
  JSTOR, Unpaywall and Semantic Scholar (no readable copy), and archive.org, which holds Fan's
  report Fan52; web searches for a verbatim statement of [CBL06, Theorem 6.11] (none found).
- Revision of 2026-11-16 (round 3): the searches of the scope referee of round 3 (2026-11-16,
  recorded in its report; among them the full reference of Kol11, the Bernoulli rounding of
  rewards (found: AG12), and "exact constant minimax regret K-armed stochastic bandit limit
  R*/sqrt(T) Gaussian continuous-time game value 2026": nothing new). Added: the Math-Net.ru page of
  Kol11 (at1708) and its full text (see Kolnogorov 2011 above); the PMLR PDF of AG12; the Mathlib
  source `Mathlib/Topology/Sion.lean` (Sion's minimax theorem, `Sion.minimax'`), read in the
  repository's `.lake` at the pinned revision.

Version 5, 2026-12-16 (results read as search results, not the papers, except CY80, read in full):

- "Knight 1971 A reduction of continuous square-integrable martingales to Brownian motion": found Cocozza and Yor (1980).
- "Karatzas Shreve Knight theorem orthogonal continuous local martingales time change independent Brownian
  motions", and "Knight's theorem orthogonal continuous martingales time change Brownian motions independent of sigma-field,
  proof by exponential martingales, deterministic grid Riemann sums": statements of Knight's theorem only.
- "approximate continuous-time bandit allocation strategy by discrete-time batched strategy with delay, replay
  allocation after initial exploration of each arm, time-changed Brownian motions multiparameter time change density of
  simple strategies": El Karoui and Karatzas (1994) and a section on batched updates of arXiv:2105.09232; nothing on a lead
  followed by a replay.

Version 5, revision round 1 of #361 (2026-12-17), after the scope referee's queries (recorded in its report), which found
Knight (1971), Meyer (1971), Mandelbaum (1987, Theorem 7) and Jacka, Warren and Windridge (2011, Lemma A.3):

- Crossref records of DOI 10.1007/BFb0065888 (Knight 1971, LNM "Martingales", pp. 19–31), 10.1007/BFb0089511 (CY80, LNM,
  Séminaire de Probabilités XIV), 10.1214/aop/1176991992 (Man87) and 10.1214/10-AAP737 (JWW11); the Numdam record
  SPS_1971__5__191_0 (Meyer 1971). Knight and Meyer are not read; CY80 credits both.
- arXiv:0911.5413v3 (JWW11), read: §1 (a strategy is an optional increasing path, (C1)–(C3)), Definition 3.3
  (ε-strategies, one process at a time), Appendix A from Theorem A.2 on: Lemma A.3, (a) uniform approximation of every
  strategy by ε-strategies, "exactly Theorem 7 of Mandelbaum [18]", (b) $C(t)\preceq C^\varepsilon(t+M\varepsilon)$, "from
  the constructive proof of (a)", details omitted.
- Man87 on Project Euclid (the article page and its PDF link): empty pages, so Theorem 7 and its proof are not read. What
  the paper takes from Man87 and JWW11, and what differs, is in its section "Sources of the techniques".

Version 8 (2026-12-28). The searches are those of the attribution audit (`catalogue/attribution/P001.md`, 50 queries). Added in this
session, for the two leads on the compactness of the policies that the audit left open:

- Dal90: the Project Euclid page is empty; the Crossref record returns only the opening of the abstract. The body is not readable,
  so the paper does not cite it.
- arXiv:2308.05668v1 (Durandard, *Dynamic delegation in promotion contests*), PDF: Definition 1, Lemma 1.18 and its proof
  read. The lemma asserts sequential compactness of the optional increasing paths for the *almost sure* convergence. We doubt
  it as printed: controls that follow independent signs $\epsilon_n(\omega)$, known at a common earlier time, have no almost surely
  convergent subsequence. It is also later than Dal90. Not cited.

Version 8, revision round 1 of #630 (2026-12-28): no new search; the queries of the scope referee are in its report. Opened for its
defects: arXiv:2302.03117v1 and v2 (HP23: the Brownian bridge), arXiv:1110.6084 (PR13: the origin of successive elimination), the JMLR
page and PDF of EMM06 (§3.1). Hirano and Wright (2017) is not read: the paper reports only that HP23 names it.

## Reading notes

What was read of each cited source is in `literature/index.md` and `literature/notes/`. Caveats
that the earlier versions printed in the paper:

- Kol12, Kol14, Kol15 (Russian originals) and Kol14a (English) were read in part, through r.jina.ai
  and a text-extraction tool that returns short quotations; Kol14 Theorem 3 is verbatim. To be
  checked against the page images. Kol20 was read whole in the Russian original; Kol16 and Kol17
  whole.
- Kol25: abstract only (the full text could not be accessed); the paper cites it for the existence
  of a three-armed numerical example only.
- Bat83, Vog60: not read; their constants $0.612$ and $0.752$ are cited through [KNS17, Theorem 1]
  and [Kol17, (3)], which were read. Vog60a: Section 1 read (OpenAlex). FvZ70: abstract read.
- ACFS02: not read; $\frac1{20}$ is cited through [GMS19, Appendix B.1] (read), the uniform
  position of the good arm through [LS, Exercise 15.2], and ACFS02 is only "see also" in the paper.
- CBL06: not read (metadata, table of contents and errata only); its constant is cited through
  [LWKW26, Section 5.2].
- Fan53: not accessible (PNAS, PMC, Europe PMC, JSTOR, Unpaywall, Semantic Scholar; PMC captcha
  again on 2026-11-16). Fan52 was read through the OCR text of the archive.org scan, the opening
  sentence of Theorem 2 verbatim. Neither is used any more: `prop:four`(a) now rests on Sion's
  theorem in the form of Mathlib (`Sion.minimax'`, whose statement was read in
  `.lake/packages/mathlib/Mathlib/Topology/Sion.lean`); Sio58 (OCR, Theorem 3.4 and its corollary)
  is cited as the original source of that theorem.
- Man87 (Theorem 7) is cited through [JWW11, Lemma A.3], which was read; Kni71 and Mey71 through CY80, which was read.
- Unread works cited only as "see also" for context: Man87, EKNJ87, Kie57, Hal69, Ste56, Obl04, DP16,
  FG21, KW24, KZ21, CB97, Cov66, GPS16, BEZ20, BCZ97, BP13, Rod78. Textbooks used for standard facts:
  EK86, Bil95, Bil99, KS91, RY99, Kal02, Kec95.

## Changes

**Version 8, revision round 1 of #630 (2026-12-28, role `revise`, Claude Opus 5.6).** Attribution, references and presentation. No
statement changes, and no argument of a proof changes.
- `lem:g-bridge` (sources of the techniques): HP23 credited before Kat25, with the differences. `def:sc`: successive elimination is credited to
  EMM06, as PR13 says, and PR13 for the radius and the regret bound. New reference EMM06.
- `cite:LS19-Thm6.1` and every citation of LS19: the printed numbers, Theorem 6 (was 6.1) and Theorem 1 (was 4.1). The label and the statement
  are unchanged.
- `lem:g-compact`, Step 5: the test function $\zeta$ lives on $C([0,1],\mathbb R^K)^2$, since the stopped allocation is not in $\mathcal A$.
- `\uses` completed: `lem:g-compact`, `lem:g-step`, `lem:g-dense`, `def:u-disc`, `def:K2-inf`, `lem:K2-tail`. The last sentence of the proof
  of `lem:g-dense` names the two lemmas it uses.
- `sec:app-lower` (introduction, table of dependencies): `prop:four`(c), not (d).
- `sec:related`: "Diffusion asymptotics" is split in three; the sentence on Kolnogorov's papers names them; the deduction from Adu26 says when
  the instances are translated, where the zero cross-variation comes from and how $\bar\sigma$ is reached; the gap paragraph mentions the limits
  of arbitrary policies.

**Version 8 (2026-12-28, erratum E5, found by `garden`, and the attributions of the audit; role `revise`, Claude Opus 5.6).** No
theorem, proposition, lemma, corollary, algorithm, assumption, macro or proof changes. No frozen statement is concerned.

Erratum E5:
- `rem:K2-size`: $0.5962\to0.5964$ and $0.6161\to0.6163$ (the old values were at $d=1.50$ and $1.55$, not suprema). Recomputed:
  $0.59640$ at $d\approx1.465$, $0.61625$ at $d\approx1.517$, $0.62661$, $0.63191$.
- `sec:exp`: "below $0.771$" becomes "below $0.78$", with the maximum $0.774$ and how it was estimated (`sec:app-exp`);
  $0.395\to0.393$. Figure 1 is unchanged (its curve is the run with $3\cdot10^4$ samples).
- `rem:many`: the sentence on a restart policy ($1.12$) is dropped: the search model was never defined, and nothing uses it.
- `def:kappa`: the example $\lambda_{100}\approx0.95$ (was $0.94$); the definition is unchanged.
- `sec:related`: ratios at $K=2$, $1.28$ and $1.60$ (were $1.27$, $1.59$).

Attributions (corrections 1–10 of `catalogue/attribution/P001.md`; the owner's answer of 2026-12-28), text only:
- 1, `def:limit`, `lem:g-compact`: Adu26, MV94, MSV90 in the sources of the techniques; "source not known" kept only for the convex
  compact set of laws given by martingale constraints. Walsh is named through MSV90 and MV94, not cited.
- 2, `thm:main`(i): new paragraph "Limits of arbitrary policies" of `sec:related`, with what follows for $K=2$.
- 3, Kat25: a sentence of the introduction; new paragraph "Simple regret"; items on the minimax theorem, on batched policies, on the
  monotonicity in $K$ and on the screening.
- 4, Bernoulli rewards for two arms: Kol20 §6, Kol21 §5 in "Two arms"; the sentence of "Gap with the literature" corrected.
- 5, `thm:u-transfer`: CN23. 6, screening: PR13 (and $\sqrt{\log(T/s)/s}$, the square root was missing). 7, `prop:K2-relax`: BSS10.
  8, `thm:bounds`: BPR13. 9, `lem:g-bridge`, and 10, the added noise: Kat25, proofs of Theorem D.5 and Lemma D.3.
- Not in the ten corrections: Thompson sampling with a flat prior is now credited to KKM13, no longer to AG13, whose Gaussian
  algorithm has the prior $\mathcal N(0,1)$ and no asymptotic optimality theorem (`literature/notes/AG13.md`). AG13 leaves `refs.bib`.

**Version 7 (2026-12-19, erratum E4, found by `prove`; role `revise`, Claude Opus 5.5).** E4 was a proof gap
in the wording of Step 1 of the proof of `prop:K2-relax`. The events $R_{ij}$, $A_{ij}$ were defined by the coordinate of
the first point of $\gamma$ on a line, with the rule "at a corner, count $R_{ij}$, then $A_{i+1,j}$". That rule is right
only when both blocks are completed at the same time. A path that completes block $j$ of arm 2 first and then runs along
$\{\tau_2=(j+1)\varepsilon\}$ to the corner was given two steps from $(i,j)$. Node by node:

- `prop:K2-relax`: **the statement is unchanged**. Step 1 of the proof parametrises $\gamma$ by time ($\tau(t)$,
  $\tau_1+\tau_2=t$), defines the completion times $\sigma_{1,i}$, $\sigma_{2,j}$ of the blocks, orders the completed
  blocks by them (arm 1 first at ties), and defines $R_{ij}$ (exactly $j$ blocks of arm 2 completed strictly before block
  $i$ of arm 1) and $A_{ij}$ (exactly $i$ blocks of arm 1 completed at or before block $j$ of arm 2) by inequalities
  between these times. The lattice path is the sequence of the counts of completed blocks. The two cases of the erratum
  (a path along the line to the corner; a diagonal passage) are given as examples. Step 2 now says why the events are
  determined by the part of $\gamma$ inside $B_o$ ($\gamma$ stays in $B_o$ up to $\sigma_{1,i}\wedge\sigma_{2,j}$, and
  $V_{ij}=R_{i-1,j}\cup A_{i,j-1}$). Steps 3 and 4 are unchanged: they use only that each completed block is exactly one
  step and that the step from $(a,b)$ is $\mathcal F_{o_{ab}}$-measurable.
- No node `\uses` `prop:K2-relax`. The remarks `prop:K2` and `prop:K2-Lnum` and the overview of the two-armed
  appendix cite its statement only; they are unchanged.
- Relation to the frozen statements: `Incognita.Statements.P001.twoArm_relaxation` (`prop:K2-relax`) is unchanged; its
  Lean proof `Incognita.P001.twoArm_relaxation` already uses these events (with 1-based indices).
- Text: the version line of the author footnote.

**Version 6 (2026-12-19, erratum E3, found by `prove`; role `revise`, Claude Opus 5.5).** E3 was a proof gap:
in Step 2 of the proof of `lem:g-dense`, the approximating policy $\pi_n$ interpolated the values of the path on
$G_n\cap[0,t_i]$, including $x(0)$, which a batched policy (`def:g-pol`(b)) does not read. Node by node:

- `lem:g-dense`: **the statement is unchanged**. Step 2 of the proof: $\iota^i_nx$ interpolates the value $0$ at
  time $0$ and $x(s)$, $s\in G_n\cap(0,t_i]$, so the proportions of $\pi_n$ are continuous functions of $U$ and of the
  values of $X$ at the batch ends of $G_n$ (of $U$ alone in the first cells), and $\pi_n$ is batched with continuous
  rules. The induction is run for every $\omega$ with $Y(0)=0$, where $X^n(0)=\tilde X(0)=0$ makes $\iota^i_n$ the
  interpolation of the values on $G_n\cap[0,t_i]$ as before (the Lipschitz bound and the interpolation error bound
  are unchanged). Under $\mathbb P_0$, $Y(0)=0$ almost surely, so the runs converge almost surely and dominated
  convergence gives the weak convergence. Steps 1 and 3 are unchanged.
- Unchanged, and using `lem:g-dense` through its statement only: `cor:g-cont` (its proof is the only node that `\uses` it).
- Relation to the frozen statements: `Incognita.Statements.P001.batched_dense` (`lem:g-dense`) is unchanged; the
  Lean proof of the repaired Step 2 is `Incognita.P001.exists_batched_refine` and
  `Incognita.P001.exists_seq_batched_of_continuous`.
- Text: the version line of the author footnote.

**Version 5, revision round 1 of #361 (2026-12-17, role `revise`, Claude Opus 5.5).** Presentation and
attribution only; no statement of `main` changes, and the mathematics of the proof of `lem:g-step` is the same.
- `lem:g-time`: the clocks are written $C_k$ (not $\theta_k$, which is the shift of `lem:g-disc` and the natural
  parameter of §2), the slope constants $c_-\le c_+$ (not $\alpha,\beta$), the compensator $A_N$ (not $D_N$); the
  exponential martingale of the hypothesis is displayed as (eq:g-expmart). Same hypotheses and conclusion. In the proof: the
  conditional identity of Step 2 is displayed; the constants $\bar\lambda$, $D$ and the vector $w_l$ are inlined; uniqueness
  of the law from the moment generating function is argued (analytic continuation to the characteristic function); each line
  of the telescoped sum of Step 4 has its reason.
- `lem:g-restart` (new, a lemma that was an inline step): a Brownian motion independent of $\mathcal G$, restarted at a
  $\mathcal G$-measurable level, is a Brownian motion independent of $\mathcal G$ and of the stopped path; scaled by
  $\mathcal G$-measurable factors, it is a Brownian motion independent of $\mathcal G$. Proved by freezing, as Step 1 of the
  proof of `lem:g-disc` (whose text is unchanged; it is not rewritten to use the new lemma, so that the accepted node and
  its Lean proof stay as they are). Used in Steps 3 and 4 of `lem:g-step`, which cited "as in Step 1 of the proof of
  Lemma B.9". Uses no node. A new result to freeze.
- `lem:g-step`: statement unchanged. Proof: the noise is written $\beta$ (not $W$, next to $\mathcal W$), the
  $\sigma$-algebras $\mathcal I_j$ (not $\mathcal K_j$), and $S$ no longer abbreviates $S_j$; $\delta$, $\delta'$ and
  $\rho_n$ are defined apart; the hypotheses of `lem:g-time` are checked one by one; the induction
  $q_{j+1}=q_j+\delta p_j\Rightarrow\tau^n(j\delta)=q_j$ is a displayed claim with its reasons; the chains of (iii) and of
  (eq:g-delay) are in `align`, a reason on each line; the measurability of $\hat Y_k(r\wedge C_k(S_j))$ is completed (the time
  $C_k^{-1}(r)\wedge S_j$ is $\mathcal H_{S_j}$-measurable, and evaluation of the stopped path is continuous); the cited
  lemmas are named. `\uses` gains `lem:g-restart`.
- Sources of the techniques: Knight (1971) and Meyer (1971) for Knight's theorem; Mandelbaum (1987, Theorem 7) as stated in
  Jacka, Warren and Windridge (2011, Lemma A.3) for the approximation by discrete strategies with a lead, with the
  differences of setting. References Kni71, Mey71, JWW11 added; CY80 completed (series, volume, editors, DOI).
- Text: the dependency table and the author footnote name `lem:g-restart`; the appendix lemmas after `lem:g-time` are
  numbered one more.

**Version 5 (2026-12-16, owner's decision; proof revision, Claude Opus 5.5 in a session of the owner).**
This is not an erratum: the proof of `lem:g-step` in version 4 is correct. It rests on the
representation of a continuous martingale as a stochastic integral, on Itô's isometry and on Doob's
inequality. The representation theorem is not in the Lean libraries used here, and formalising it is
a long work for this single use, on which 18 of the 26 statements still open on 2026-12-16 wait. The
owner prefers that the paper and the Lean carry the same proof, hence a new version rather than another route
in `formalisation.tex`. AGENTS.md §5.6 lists presentation revisions and errata; a proof replaced by a
simpler one is neither, and is submitted as the owner's decision. Node by node:

- `lem:g-time` (new): if $\exp(\langle h,Z\rangle-\frac12\sum_kh_k^2\theta_k)$ is a martingale for every $h$
  and the clocks $\theta_k$ have slopes between two positive constants, the processes
  $Z_k\circ\theta_k^{-1}$ are independent Brownian motions, and so are their increments after
  $\theta(s)$, independently of the past at $s$. It is a form of Knight's theorem. The proof is that of
  Cocozza and Yor (1980), with sums over a deterministic grid in place of stochastic integrals. It uses
  no other node.
- `lem:g-step`: **the statement is unchanged**; the proof is new. The policy takes a lead of $1/n$ on every
  arm, then replays the proportions of the limit policy, which it has already observed. Its Step 4 writes
  the result in the form required by `lem:g-real`, whose statement and proof are unchanged. Its `\uses`
  gains `lem:g-time`, `lem:g-like` and `def:risk`.
- Unchanged, but using `lem:g-step`: `lem:g-dense` and `prop:four`(b). They use its statement only (and, for the last claim of
  `lem:g-dense`, the last sentence of its proof, which is unchanged).
- Text: the Role line of `lem:g-like` (one use added); the sentence after `lem:g-UA` no longer lists the martingale representation among the tools;
  the table of dependencies of the appendix on the limit game; one item added to the sources of the
  techniques; the version line of the author footnote; the reference `CY80`.
- Relation to the frozen statements: `Incognita.Statements.P001.discrete_dense` (`lem:g-step`) and
  `Incognita.Statements.P001.realize_discrete` (`lem:g-real`) are unchanged. `lem:g-time` is a new result to
  freeze.
- Verification: a first version of the argument (a note in French, outside the repository) was checked
  step by step by an independent AI agent, which found no error, tested the cells numerically and simulated
  the law of `lem:g-time`. A second independent agent checked the text of this version: no error; its remarks
  (among them, that the proportions $p_{jk}$ are always positive, which removed a case of Step 4) are included.

**Version 4 (2026-12-09, erratum E2, found by `formalize-statements`; role `revise`, Claude Opus
5.5).** E2 was a proof gap. `lem:K2-conv` was stated for every $S\in(0,\frac14]$, but its
convergence ran along the $\delta$ with $1/\delta\in\mathbb N$ and $4S/\delta\in\mathbb N$, and
there are none when $S$ is irrational. Of the two fixes that E2 proposes, the version takes the
second, which keeps the statement for every $S$. Node by node:

- `def:K2-tc`: the input of $\mathrm{TC}_\delta(b,S)$ is a $\delta$ with $1/\delta\in\mathbb N$
  (the condition $4S/\delta\in\mathbb N$ is dropped). Its decision times are the multiples of
  $\delta$ in $[0,1]$ together with $4S$, so its batch ends in clock are
  $\frac\delta4\mathbb N\cup\{S\}$. The continuous-time policy $\mathrm{TC}(b,S)$ is unchanged. The
  paragraph after the definition says the policy is batched (`def:batched` allows any finite
  grid), that only the two batches adjacent to $4S$ may be shorter, and that the grid is the old one
  when $4S/\delta\in\mathbb N$.
- `lem:K2-conv`: the same conclusions, for every $S\in(0,\frac14]$. The convergence runs along all
  $\delta$ with $1/\delta\in\mathbb N$. Step 1 of the proof now says that the batched stopping clock
  is at least the continuous one because the batch ends lie in $[0,S]$, takes $\eta$ below $S$ minus
  the continuous stopping clock, finds a point of
  $\frac\delta4\mathbb N$ in the interval once $\delta/4$ is less than its length, and notes that $S$ is a batch end for
  every $\delta$ (the point that failed for irrational $S$). Step 3 says why
  $\mathrm{TC}_\delta$ is batched (finitely many decision times).
- Unchanged, but reading the new `def:K2-tc`: `lem:K2-lip`. Its bound for $\mathrm{TC}_\delta$
  uses only that the commitment clock is a stopping time bounded by $S$, which still holds, and "every
  admissible $\delta$" now means every $\delta$ with $1/\delta\in\mathbb N$. Also unchanged:
  `lem:K2-rho`, `lem:K2-series`, `lem:K2-cell` and `lem:K2-tail` (they concern only the
  continuous-time $\mathrm{TC}(b,S)$), and the remarks `prop:K2` and `prop:K2-Unum` (they apply
  `lem:K2-conv` with $S=0.21$).
- Relation to the frozen statement `Incognita.Statements.P001.twoArm_tc_batched`: its convergence
  claim quantifies over the $N=1/\delta$ with $4SN\in\mathbb N$. For those $N$ the new grid is the old
  one, so that claim is a special case of the new lemma, and its other two claims are the lemma's
  conclusions. Whether a new frozen statement is needed is for `formalize-statements`.
- Text: the version line of the author footnote.

**Version 3 (2026-12-04, erratum E1, owner's decision; role `revise`, Claude Opus 5.5).** A result
of a paper of the library is proved in exact arithmetic; a bound that rests on floating-point
accuracy is numerical evidence. Node by node:

- `prop:K2`: was a proposition stated under (H$_{\rm fp}$); now a remark (same label, labels are
  never renamed), titled "numerical evidence, computer-assisted, in double precision, not
  certified", with the same numbers and the same hypothesis; its `\uses` is removed (a remark is not
  a node). A paragraph before it, "What is proved for two arms", displays $0.2256\le V_2\le4$
  (`thm:bounds` at $K=2$). The paragraph after it says that no result of the paper rests on
  (H$_{\rm fp}$) and lists the exact results, now naming `prop:K2-Lexact`.
- `prop:K2-Lnum`: was a proposition with items (i) (exact arithmetic) and (ii) (the runs, under the
  accuracy assumption). Item (ii) is now the remark `prop:K2-Lnum` (same label; same numbers, same
  assumption), and its former proof Steps 2–4 are a paragraph "Derivation of Remark … under its
  assumption" (Steps 1–3, text unchanged except the numbering and the last sentence). Item (i) is
  the new proposition **`prop:K2-Lexact`** (new label), with the same content, its quantifiers
  written out ("for all inputs of `def:K2-inf`"), `\uses{def:K2-inf, def:K2-W}`, and as proof the
  former Step 1 (`\uses{def:K2-inf, lem:K2-step, def:K2-step, def:K2-W}`). The Idea paragraph is
  split between the two.
- `prop:K2-Unum`: was a proposition stated under the accuracy assumption; now a remark (same
  label, same numbers, same assumption); its former proof is a paragraph "Derivation of Remark …
  under its assumption", unchanged except the last sentence.
- Former proof block "Proof of Proposition `prop:K2`: overview" (`\proves{prop:K2}`): now the
  subsection "Overview, and the derivation of Remark `prop:K2`", outside any proof environment.
  "In what sense this is a proof" became "What is proved and what is computed"; the skeleton says
  which lines hold under (H$_{\rm fp}$); the dependency table names `prop:K2-Lexact` and
  `lem:K2-cell`; the caption of Table `tab:K2-runs` says "not certified: numerical evidence".
- Text only (no node changed): the abstract, the contribution "Two arms", "Nature of the
  constants" and "Scope" after `thm:main`, "How the proofs work" (difficulty and map of the
  appendices), Table `tab:related` (a row for `thm:bounds` at $K=2$; the row of Remark `prop:K2`
  says "numerical evidence, not proved"), the comparison paragraph after it, the explicit instance
  of `sec:examples`, the conclusion, the title and the introduction of Appendix `sec:app-K2`, the
  paragraph "What certified means here", the Role lines after `lem:K2-lip`, `lem:K2-tail`,
  `lem:K2-cell`, the implementation note after `def:K2-inf`, `rem:K2-fp` (one reference),
  "What is not certified" (interval arithmetic would make a computer-assisted proof; the proved
  bounds until then), Sources of the techniques (references to `prop:K2-Lexact`, `lem:K2-cell`,
  `lem:K2-tail`, `lem:K2-series` instead of the remarks), and the version line of the author
  footnote.
- Unchanged: every other node, among them `lem:K2-box`, `prop:K2-relax`, `lem:K2-step`,
  `lem:K2-conv`, `lem:K2-series`, `lem:K2-cell`, `lem:K2-tail`, `rem:K2-fp` (its a priori analysis)
  and the numbers of Table `tab:K2-runs`. No node `\uses` a remark any more: the only nodes that
  used `prop:K2-Lnum` and `prop:K2-Unum` were the statement and the proof of `prop:K2`.

Version 2 (2026-12-01): attribution correction of the owner (the `\author` block only).
Version 1 (2026-11-14): the revisions during refereeing are recorded in the notebook.
