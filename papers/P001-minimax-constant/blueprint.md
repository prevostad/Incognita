# Blueprint of P001-minimax-constant

Lean names of the paper's nodes. Statuses are computed by the audit, not stored here.

Phase 1 is split in several pull requests (AGENTS.md §6.1, at most about 800 lines of Lean each).
The first one adds the definitions of the model and of the limit game with their checks and catalogue
entries; the second one adds the constants of `def:kappa`, the translations and relabellings of
`lem:g-act`, the frozen statements of `thm:main`, `prop:four` and `thm:bounds`, their witnesses and
their back-translations. Rows marked *planned* name what a later statements pull request freezes;
they are not on `main` yet. Since the owner's rule of 2026-12-01 (AGENTS.md §6.1, §9), every result
of the paper is frozen, the appendix results included: the rows *not frozen yet* wait for later
statements pull requests (or for definitions, Open problems).

| Label | Kind | Lean name | Notes |
|---|---|---|---|
| def:regret | definition | Incognita.StochasticBandits.minimaxRegret | new; learners are LML's `Algorithm Unit α ℝ`, the regret is LML's `regret`; $R_T(\pi,\nu)$ inline as `∫ ω, regret ν IT.action T ω ∂(trajMeasure alg (Environment.bandit ν))`; $\mathcal C^K$ = `productClass fun _ ↦ C` (P007) |
| def:class | definition | Incognita.StochasticBandits.subGaussClass | new |
| def:regular | definition | Incognita.StochasticBandits.RegularR1, Incognita.StochasticBandits.RegularR2, Incognita.StochasticBandits.IsRegular | new; (R1), (R2), and both |
| def:lowR2 | definition | Incognita.StochasticBandits.ContainsExpFamily, Incognita.StochasticBandits.ContainsPerturbations | new; the two cases of (R2); the family is LMLExplore's `Measure.expFamily ν₀ id θ` |
| def:alloc | definition | Incognita.StochasticBandits.LimitGame.Omega, Incognita.StochasticBandits.LimitGame.allocations, Incognita.StochasticBandits.LimitGame.filtration | new |
| def:limit | definition | Incognita.StochasticBandits.LimitGame.IsLimitPolicy | new; brackets written by martingales (Modelling decisions) |
| def:risk | definition | Incognita.StochasticBandits.LimitGame.likelihood, Incognita.StochasticBandits.LimitGame.loss, Incognita.StochasticBandits.LimitGame.risk, Incognita.StochasticBandits.LimitGame.value, Incognita.StochasticBandits.LimitGame.bayesValue | new; in `ℝ≥0∞` |
| def:batched | definition | Incognita.StochasticBandits.LimitGame.valueOn, Incognita.StochasticBandits.LimitGame.localValue | new; $V_K(H)$ and $V_K^{\mathrm{loc}}$; the batched value $V^\flat(H)$ is not defined (Open problems) |
| def:g-pol | definition | (not defined) | strong model, discrete and batched policies (Open problems) |
| def:kappa | definition | Incognita.StochasticBandits.uStar, Incognita.StochasticBandits.aStar, Incognita.StochasticBandits.kappa, Incognita.StochasticBandits.lambdaK | new; `h` is Mathlib's `Real.binEntropy` |
| def:sc | definition | (not defined) | Screen-Core (Open problems) |
| def:opt2 | definition | (not defined) | Opt₂ has no proved guarantee in the paper; nothing to freeze |
| lem:g-act | definition | Incognita.StochasticBandits.LimitGame.shiftMap, Incognita.StochasticBandits.LimitGame.translate, Incognita.StochasticBandits.LimitGame.relabelPath, Incognita.StochasticBandits.LimitGame.relabelMap, Incognita.StochasticBandits.LimitGame.relabel | new; the maps $\Phi_c$, $R_\sigma$ and the actions $\mathcal T_c$, $\mathcal P_\sigma$ of the lemma's setting, used by `four_invariant`; the lemma itself is not frozen yet |
| lem:g-act | lemma (iii), proved | Incognita.P001.isLimitPolicy_map_dup, Incognita.P001.risk_map_dup | duplication of an arm, used by the proof `Incognita.P001.four_mono`; the map $J$ is any `Φ : Omega (Option α) → Omega α` adding the coordinates of the arm `none` to those of an arm `k₀` (hypotheses `hΦ₁`, `hΦ₂`; no definition in a proof pull request), and $h'=(h_1,\dots,h_K,h_1)$ is `fun o ↦ o.elim (h k₀) h`; not a frozen statement (the lemma is not frozen yet) |
| thm:main | frozen | Incognita.Statements.P001.tendsto_minimaxRegret | the limit, for a regular class, in eventual form |
| thm:main | frozen | Incognita.Statements.P001.lower_bound | part (i): the lower bound under (R2) alone |
| thm:main | frozen | Incognita.Statements.P001.upper_bound | part (ii): the upper bound under (R1) alone, as a bound on $R^\star$; the claim on Screen-Core waits for def:sc |
| cor:examples | frozen (planned) | Incognita.Statements.P001.examples_unitLaws, examples_bernoulli, examples_bernoulli_half, examples_interval, examples_gaussian, examples_gaussian_box | one statement per class, and the non-asymptotic Gaussian bound; next statements pull request |
| prop:four | frozen | Incognita.Statements.P001.four_minimax | (a) |
| prop:four | frozen | Incognita.Statements.P001.four_local | (b), $V_K=V_K^{\mathrm{loc}}$; the parts on $V^\flat$ wait for def:g-pol |
| prop:four | frozen | Incognita.Statements.P001.four_translate, Incognita.Statements.P001.four_invariant, Incognita.Statements.P001.four_mono | (c): translated sets, the invariant minimax policy, $V_K\le V_{K+1}$ |
| thm:bounds | frozen | Incognita.Statements.P001.bounds | the two-sided bound |
| thm:bounds | frozen | Incognita.Statements.P001.bounds_gaussian | the non-asymptotic Gaussian bound |
| cor:four-c | frozen (planned) | Incognita.Statements.P001.local_gaussian | the local Gaussian minimax regret, in eventual form; next statements pull request |
| prop:K2 | not frozen | | the paper says it is not a statement to formalise (it rests on (H$_{\mathrm{fp}}$), about two computer runs) |
| thm:u-upper | not frozen yet | | needs def:sc and def:u-batched (Open problems) |
| thm:lowEF, prop:lowtilt, prop:u-local, cor:u-gauss, cor:g-cont, prop:K2-relax, prop:K2-Lnum, prop:K2-Unum | not frozen yet | | appendix results, to be frozen by later statements pull requests; cor:u-gauss is the Gaussian part of cor:examples (planned `examples_gaussian_box`); cor:g-cont needs def:g-pol |
| lem:* | not frozen yet | | to be frozen by later statements pull requests, except those about the strong model, which wait for def:g-pol (Open problems) |
| cite:GMS19-Lemma1, cite:LS19-Thm6.1 | cited | (added by prove) | |

Checks of the definitions (AGENTS.md §6.4), proved in this pull request:

- `Incognita/StochasticBandits/Minimax.lean`: `minimaxRegret_singleton`,
  `ofReal_le_minimaxRegret_gaussian` (the lower bound $\frac1{16}\sqrt{(K-1)T}$ of [LS, Theorem
  15.2] from LMLExplore), `minimaxRegret_gaussian_ne_zero`; `gaussianReal_mem_subGaussClass`,
  `unitLaws_subset_subGaussClass`, `dirac_not_mem_subGaussClass`; `regularR1_subGaussClass`,
  `not_regularR1_dirac`, `containsPerturbations_univ`, `not_regularR2_dirac`, `isRegular_gaussian`
  (the Gaussian laws with means in $[a,b]$ and variance at most $\bar\sigma^2$),
  `isRegular_unitLaws` (the laws on $[0,1]$, with $\bar\sigma=\frac12$).
- `Incognita/StochasticBandits/LimitGameChecks.lean`: `singleArm_mem_allocations`,
  `uniform_mem_allocations`, `zero_not_mem_allocations`; `isLimitPolicy_singleArmPolicy`,
  `IsLimitPolicy.integral_sq_eq`, `not_isLimitPolicy_dirac`; `risk_zero`, `risk_singleArmPolicy`;
  `value_eq_valueOn_univ`, `valueOn_mono`, `bayesValue_dirac`, `localValue_le_value`,
  `valueOn_singleton_zero`; for `lem:g-act`, `measurable_shiftMap`, `measurable_relabelMap`
  (`translate` and `relabel` are images by measurable maps, not junk values), `translate_zero`,
  `relabel_one` (the identities), `risk_translate`, `risk_relabel` (known cases, `lem:g-act`(i),
  (ii): $r(\mathcal T_c Q,h)=r(Q,h-c\mathbf 1)$, which pins the signs of `translate`, and
  $r(\mathcal P_e Q,h)=r(Q,h\circ e^{-1})$).
- `Incognita/StochasticBandits/MinimaxConstants.lean` (`def:kappa`): `uStar_pos`, `exp_uStar`,
  `eq_uStar_of_exp_eq` ($u^\star$ is the unique positive root of $e^u=1+2u$, so the infimum that
  defines it is not a junk value), `one_lt_uStar`, `uStar_lt_two`; `kappa_pos`, `kappa_lt_one`,
  `kappa_eq` (the paper's second formula $\kappa=\sqrt2(1-e^{-u^\star})/\sqrt{u^\star}$);
  `lambdaK_two` ($\lambda_2=\frac14$, as in the paper), `lambdaK_pos`.
- `Incognita/P001/Witnesses.lean`: the joint satisfiability `Incognita.P001.<name>_satisfiable`
  of each frozen statement (two arms, `Bool`; the laws on $[0,1]$, regular with variance
  $\frac12$; a nonempty compact box; $T=4\ge2u^\star$).
- `Incognita/ForTauCeti/Probability/BrownianMotion/Martingale.lean`: the martingales $W$ and
  $W_t^2-t$ of a filtered Brownian motion (Tau Ceti's `IsFilteredPreBrownianReal`), used by the
  witness of `IsLimitPolicy`.

## Modelling decisions

- **Arms.** A finite type `α` with `[Fintype α] [DecidableEq α] [MeasurableSpace α]
  [MeasurableSingletonClass α]`, and `[Nontrivial α]` for $K\ge2$, as the roadmap pins. The paper
  enumerates the arms because its policies break ties by the smallest index; no frozen statement
  involves a policy of the paper, and the values do not depend on the enumeration
  ([INC-P001, Proposition `prop:four`(c)]). $\mathbb R^K$ is `α → ℝ`. The planned monotonicity
  $V_K\le V_{K+1}$ is `value α ≤ value (Option α)`.
- **Rounds.** LML's rounds `0, …, T - 1`; the paper's $N_k(T)$ counts the pulls in rounds
  $1,\dots,T$: the same quantity.
- **Learners and the minimax regret.** A horizon-dependent policy $(\pi_T)_T$ is evaluated at
  horizon $T$ by $\pi_T$ only, so $R^\star(T)=\inf_\pi\sup_\nu R_T(\pi,\nu)$ at a fixed $T$ is an
  infimum over single LML learners `Algorithm Unit α ℝ`. An LML learner draws each action from a
  kernel of the history (past actions and rewards): by Kuhn's theorem (the history recalls the
  learner's own actions), these behavioural policies give the same laws of the interaction as the
  policies with an external randomization $U$ of the paper, so the infimum is the same.
  `minimaxRegret E T` is in `ℝ≥0∞`, `⨅ alg, ⨆ ν ∈ E, ⨆ (_ : IsMarkovKernel ν), ofReal R_T`; the
  regret is bounded (finitely many arms), so its Bochner integral is the expectation. $R_T$ is
  LML's `regret`, $\sum_{s<T}\Delta_{A_s}$, whose expectation is $\sum_k\Delta_k\mathbb E N_k(T)$.
- **Classes.** A class of laws is a `Set (Measure ℝ)`; $\mathcal C^K$ is P007's
  `productClass fun _ ↦ C`. Means are Bochner integrals `∫ x, x ∂ν`; variances are `evariance id ν`
  in `[0, ∞]` (so that "variance at least $\sigma_0^2$" also holds for an infinite variance, which
  Case 3 of the proof of `thm:main`(i) allows); the sub-Gaussian condition of `def:class` is
  Mathlib's `HasSubgaussianMGF (fun x ↦ x - mean) (σ_p²).toNNReal ν`, which contains the
  integrability of $e^{\lambda(X-\mu)}$ that the inequality presupposes.
- **(R1).** `RegularR1 C σ̄ := 0 < σ̄ ∧ ∃ a b σ_p, a < b ∧ σ̄ ≤ σ_p ∧ C ⊆ subGaussClass a b σ̄ σ_p`;
  `0 < σ̄` is part of `def:class`.
- **(R2)** is read as the paper's own precise form, Definition `def:lowR2`: for every
  $\sigma_0\in(0,\bar\sigma)$ a probability $\nu_0\in\mathcal C$ with a finite mean and
  `ofReal σ₀² ≤ evariance id ν₀`, and (a) `ContainsExpFamily C ν₀` or (b)
  `ContainsPerturbations C ν₀`. The range $(0,\bar\sigma)$ of $\sigma_0$: a standard deviation is
  nonnegative, and $\sigma_0\le0$ asks nothing more (a negative $\sigma_0$ with $\sigma_0^2>\bar\sigma^2$
  would make (R2) contradict (R1), which the paper does not mean).
  - (a) The family is the tilt $\nu_\theta\propto e^{\theta x}\nu_0(dx)$ of $\nu_0$ itself, LMLExplore's
    `ν₀.expFamily id θ` (Mathlib's `Measure.tilted`); `def:lowR2`(a) writes it from any base measure
    with $\nu_{\theta_0}=\nu_0$, which is the same family reparametrized by $\theta-\theta_0$. "Natural
    parameter space contains a neighbourhood of $0$" is `0 ∈ interior (integrableExpSet id ν₀)`. The
    three intervals $(-\beta_0,\beta_0)$, $(-\beta_0,0]$, $[0,\beta_0)$ are the two sides and the one
    side. For $\theta$ outside the natural parameter space `expFamily` is a junk measure, but
    $\beta_0$ can always be shrunk into the neighbourhood, so the existential is the paper's.
  - (b) $(1+tg)\nu_0$ is `ν₀.withDensity (fun x ↦ ENNReal.ofReal (1 + t * g x))`; "bounded Borel
    $g$" is `Measurable g ∧ ∃ G, ∀ x, |g x| ≤ G`; the paper's "is a probability measure in
    $\mathcal C$ for every $|t|\le t_g$" is "is in $\mathcal C$": for $|t|\le t_g\le1/\sup|g|$ the
    density is nonnegative with integral $1$, and $t_g$ can always be shrunk.
- **The canonical space.** `Omega α := C(I, α → ℝ) × C(I, α → ℝ)` (time `I = unitInterval`), with
  Mathlib's Borel σ-algebra of the compact-open topology on each factor
  (`ContinuousMap.measurableSpace`; it is also the σ-algebra of the evaluations). The paper's
  $\Omega=C_0([0,1],\mathbb R^K)\times\mathcal A$ is the closed (`measurableSet_setOf_mem_allocations`)
  subset where $X(0)=0$ and $\tau\in\mathcal A$; a probability on $\Omega$ is a probability on
  `Omega α` carried by it (`IsLimitPolicy.ae_mem`), and the coordinate filtration restricts to the
  paper's.
- **Allocations.** `allocations α`: `∀ k, Monotone (τ · k)`, `τ 0 = 0`, `∀ t, ∑ k, τ t k = t`; the
  values in $[0,1]^K$ follow (`mem_Icc_of_mem_allocations`).
- **Filtration.** `filtration α` is Mathlib's `Filtration.natural` of the coordinates
  $(X(t),\tau(t))$: the raw filtration $\sigma((X(s),\tau(s)),s\le t)$ of `def:alloc`. The usual
  augmentation is not needed (the paper's Lemma `lem:g-UA`).
- **Limit policies.** "X is a continuous $(\mathcal F_t)$-martingale with
  $\langle X_k,X_j\rangle=\mathbf 1\{k=j\}\tau_k$" is written by the martingales that define the
  brackets: each `X_k` and each `X_k X_j - 1{k = j} τ_k` is a Mathlib `Martingale` for `filtration α`
  under `Q` (`IsLimitPolicy.martingale`, `IsLimitPolicy.martingale_mul`). This is the paper's own
  characterization, Lemma `lem:g-compact`(i) (processes $X_k$, $X_k^2-\tau_k$, $X_kX_j$ for
  $k\ne j$): the bracket of continuous local martingales is the unique continuous adapted process of
  finite variation $A$ with $MN-A$ a local martingale, $\tau$ is such a process, and the local
  martingales are true martingales because $\tau\le1$ (Burkholder–Davis–Gundy). Mathlib has no
  quadratic variation of continuous-time martingales, so this form is also the only one available.
  Paths are continuous by definition of `Omega`.
- **Risk and values.** `likelihood α h ω = exp(∑ h_k X_k(1) - (∑ h_k² τ_k(1)) / 2)`,
  `loss α h ω = ∑ (⨆ i, h i - h k) τ_k(1)`, `risk α Q h = ∫⁻ ofReal (likelihood * loss) ∂Q` in
  `ℝ≥0∞` (the integrand is nonnegative on the allocations, so this is the paper's expectation, finite
  or not). `value`, `valueOn H`, `bayesValue prior` are `⨅ Q (_ : IsLimitPolicy α Q)` of
  `⨆ h`, `⨆ h ∈ H`, `∫⁻ h, risk α Q h ∂prior`, all in `ℝ≥0∞`: the paper's infima, attained by its
  Lemma `lem:g-min` but not assumed attained here. `localValue α = ⨆ M > 0, valueOn α [-M, M]^α`
  (`Set.univ.pi fun _ ↦ Set.Icc (-M) M`).
- **Limits** are in eventual form, as the roadmap pins and the paper allows
  (Section `sec:setting`): $\lim_T R^\star(T)/\sqrt T=L$ in $[0,\infty]$ is
  `(∀ c < L, ∀ᶠ T in atTop, c * ofReal √T ≤ R⋆ T) ∧ (∀ c > L, ∀ᶠ T in atTop, R⋆ T ≤ c * ofReal √T)`
  with `c : ℝ≥0∞`, and $L=\bar\sigma V_K$ is `ENNReal.ofReal σ̄ * value α`.
- **Witnesses of the limit game.** Mathlib defines Brownian motion (`IsPreBrownianReal`,
  `IsBrownianReal`) but does not construct one, and a limit policy contains a Brownian motion
  ($\sum_k\tau_k(t)=t$). The witness `isLimitPolicy_singleArmPolicy` is therefore stated for any
  Brownian motion relative to a filtration (Tau Ceti's `IsFilteredPreBrownianReal`) with continuous
  paths starting at $0$: the policy that gives all the time to one arm. The same holds for
  `valueOn_singleton_zero` and `risk_singleArmPolicy`. The non-vacuity witnesses of the planned
  frozen statements do not need a limit policy: their hypotheses are about the classes of laws.

- **The constants of `def:kappa`.** `uStar := sInf {u | 0 < u ∧ exp u = 1 + 2u}`: the set is the
  single point of $(1,2)$ (`exists_roots_eq_singleton`), so the infimum is the paper's "positive
  root" and no junk value. `aStar := √(2 uStar)`, `kappa := 2 aStar / (1 + aStar²)`,
  `lambdaK K := exp (-(K · binEntropy (1/K)) / (K - 1))` with Mathlib's `Real.binEntropy` (natural
  logarithm, as the paper's $\mathrm h$); for $K=1$ the division by $0$ gives $\lambda_1=1$, and
  the statements use $K\ge2$ only.
- **Translations and relabellings** (`lem:g-act`). `shiftMap α c ω = (ω.1 + c • ω.2, ω.2)` is
  $\Phi_c(x,a)=(x+ca,a)$; `translate α c Q` is the image by $\Phi_c$ of
  `Q.withDensity (ofReal ∘ likelihood α (fun _ ↦ -c))`, the paper's $\ell_{-c\mathbf 1}\cdot Q$.
  `relabelMap α e ω = ((x_{e(k)})_k, (a_{e(k)})_k)` is $R_\sigma$ with $\sigma=e$, and
  `relabel α e Q = Q.map (relabelMap α e)` is $\mathcal P_\sigma Q$. They are defined for every
  measure `Q`; the paper applies them to limit policies, and the frozen statement `four_invariant`
  applies them to a limit policy only.
- **Classes of the non-asymptotic Gaussian bound.** "Unit-variance Gaussian rewards with means in
  $[0,1]$" is the class `{Q | ∃ m ∈ [0, 1], Q = gaussianReal m 1}`, the horizon `T : ℕ` is
  compared with $2u^\star(K-1)$ as a real number.
- **Finitely supported priors** (`prop:four`(a)): a probability measure on `α → ℝ` that gives mass
  $0$ to the complement of a finite set (`∃ s : Finset (α → ℝ), prior (↑s)ᶜ = 0`), the set
  $\mathcal P_f$ of the paper's proof.
- **$K+1$ arms** (`prop:four`(c)): `Option α`, the arms of `α` and one more.

## Back-translations

Each frozen statement read from the Lean alone, then its differences with the paper's node. In all
of them the arms are a finite type `α` with at least two elements (`[Fintype α] [Nontrivial α]`,
$K=|α|$), `V_K` is `LimitGame.value α ∈ [0, ∞]` and `R⋆` is `minimaxRegret (productClass fun _ ↦ C) T
∈ [0, ∞]`, the infimum over LML learners of the supremum over the instances with every arm in `C`
of the expected regret after `T` rounds.

- **`tendsto_minimaxRegret`** (`thm:main`). *Lean*: if `C` is regular with variance `σ̄`
  (`IsRegular C σbar`: (R1) and (R2)), then for every `c < ofReal σ̄ · V_K` eventually
  `c √T ≤ R⋆(T)`, and for every `c > ofReal σ̄ · V_K` eventually `R⋆(T) ≤ c √T`; that is,
  $R^\star(T)/\sqrt T\to\bar\sigma V_K$ in $[0,\infty]$. *Differences*: the limit in eventual form
  (the paper allows it, Section `sec:setting`); learners are LML's, rounds from $0$; the precise
  claims (i) and (ii) are the next two statements, and the Screen-Core claim of (ii) is not frozen.
- **`lower_bound`** (`thm:main`(i)). *Lean*: if `C` satisfies (R2) with the constant `σ̄`
  (`RegularR2 C σbar`), then for every `c < ofReal σ̄ · V_K`, eventually `c √T ≤ R⋆(T)`: the
  $\liminf$ of $R^\star(T)/\sqrt T$ is at least $\bar\sigma V_K$. *Differences*: (R2) in the precise
  form of `def:lowR2`; no (R1), as the paper says; the quantitative form with error $O(T^{-1/4})$
  (`thm:lowEF`, `prop:lowtilt`) is not part of it.
- **`upper_bound`** (`thm:main`(ii)). *Lean*: if `C` satisfies (R1) with variance `σ̄`
  (`RegularR1 C σbar`), then for every `c > ofReal σ̄ · V_K`, eventually `R⋆(T) ≤ c √T`: the
  $\limsup$ is at most $\bar\sigma V_K$. *Differences*: no (R2), as the paper says; the claim that
  Screen-Core attains the bound is not frozen (it needs `def:sc`, Open problems): this statement is
  its consequence for $R^\star$.
- **`four_minimax`** (`prop:four`(a)). *Lean*: `V_K` equals the supremum, over the probability
  measures `prior` on `α → ℝ` carried by a finite set, of `bayesValue α prior`, the infimum over
  limit policies of `∫⁻ h, risk α Q h ∂prior`. *Differences*: none beyond the encoding of "finitely
  supported" and the values in $[0,\infty]$.
- **`four_local`** (`prop:four`(b)). *Lean*: `value α = localValue α`, where `localValue α` is the
  supremum over `M > 0` of `valueOn α ([-M, M]^α)`. *Differences*: the supremum is the paper's
  $\lim_M$ ($V_K([-M,M]^K)$ is nondecreasing in $M$); the identities with $V^\flat$ are not frozen
  (batched policies are not defined).
- **`four_translate`** (`prop:four`(c), first claim). *Lean*: for every compact `H ⊆ α → ℝ` and
  every real `c`, `valueOn α` of the image of `H` by `h ↦ h + c𝟙` equals `valueOn α H`.
  *Differences*: none (the paper defines $V_K(H)$ for compact $H$).
- **`four_invariant`** (`prop:four`(c), second claim). *Lean*: there is a measure `Q` on
  `Omega α` that is a limit policy, whose worst-case risk `⨆ h, risk α Q h` equals `V_K`, with
  `relabel α e Q = Q` for every permutation `e` of the arms and `translate α c Q = Q` for every
  real `c`. *Differences*: "symmetric in the arms" and "invariant by translation" are read as the
  invariances $\mathcal P_\sigma Q=Q$ and $\mathcal T_cQ=Q$ under the actions of `lem:g-act`, as in
  Step 2 of the paper's proof of (c).
- **`four_mono`** (`prop:four`(c), third claim). *Lean*: `value α ≤ value (Option α)`.
  *Differences*: $K+1$ arms are `Option α`.
- **`bounds`** (`thm:bounds`, first claim). *Lean*: `ofReal (κ λ_K √(K - 1)) ≤ V_K` and
  `V_K ≤ ofReal (2 √2 √K)`, with `K = Fintype.card α`, `κ = kappa`, `λ_K = lambdaK K`.
  *Differences*: the real bounds embedded in $[0,\infty]$; nothing else. With `kappa_pos` and
  `lambdaK_pos` it also gives $V_K>0$, the exclusion of `value` (Open problems).
- **`bounds_gaussian`** (`thm:bounds`, second claim). *Lean*: for every natural `T` with
  `2 u⋆ (K - 1) ≤ T`, `ofReal (κ λ_K √((K - 1) T)) ≤ R⋆(T)` for the class of the Gaussian laws
  `gaussianReal m 1`, `m ∈ [0, 1]`. *Differences*: none beyond the encoding of the class and the
  learners; it needs no `[DecidableEq α]` (no limit game in its type).

## Open problems

- **The batched value $V^\flat(H)$ and the strong model** (`def:g-pol`, the batched policies of
  `def:batched`, `def:u-batched`, `def:u-disc`): the strong model is the space
  $[0,1]\times C([0,\infty),\mathbb R)^K$ with the Wiener measures with drifts, which Mathlib does not
  construct. Without it, `prop:four`(b) is frozen without the batched value ($V_K=V_K^{\mathrm{loc}}=
  \lim_M V_K([-M,M]^K)$), and `cor:g-cont` is not frozen. A later pull request can define batched
  policies on any probability space carrying an independent uniform variable and independent
  Brownian motions (the risk only depends on their law).
- **Screen-Core** (`def:sc`) and `thm:u-upper`: Screen-Core runs the discretization (`def:u-disc`) of
  a continuous batched limit policy (`def:u-batched`) on virtual arms with added Gaussian noise.
  Defining it as an LML learner needs the batched policies above; the planned `upper_bound` freezes
  the consequence for $R^\star$ ($\limsup R^\star(T)/\sqrt T\le\bar\sigma V_K$ under (R1)), and the
  claim that Screen-Core attains it waits for these definitions.
- **`cor:examples` and `cor:four-c`**: planned for the next statements pull request (this one
  reached the size limit of AGENTS.md §6.1). `cor:examples` needs the classes of the examples (the
  laws on $[a,b]$, the Bernoulli laws, those of mean at most $\frac12$, the Gaussian laws with
  $\mu\in[a,b]$, $\sigma\le\bar\sigma$); `cor:four-c` needs the local Gaussian instances
  $(\mathcal N(h_k/\sqrt T,1))_k$ and a minimax regret over a set of instances indexed by $h$.
- **The appendix results** (`thm:lowEF`, `prop:lowtilt`, `prop:u-local`, `cor:u-gauss`, the
  lemmas `lem:*`, `prop:K2-*`): to be frozen by later statements pull requests (owner,
  2026-12-01). Those about the strong model, discrete or batched policies (`lem:g-disc`,
  `lem:g-step`, `lem:g-dense`, `lem:g-bridge`, `cor:g-cont`, `thm:u-transfer`, …) wait for
  `def:g-pol`; `prop:K2` is not a statement to formalise (it rests on (H$_{\mathrm{fp}}$)).
- **Exclusion of `value`**: that $V_K$ is not $0$ is the lower bound of `thm:bounds`, a frozen
  statement; no cheaper exclusion is known without a construction of Brownian motion.
