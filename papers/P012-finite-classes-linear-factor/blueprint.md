# Blueprint of P012-finite-classes-linear-factor

Lean names of the paper's nodes. Statuses are computed by the audit, not stored here.

The paper has 43 results (theorems, propositions, corollaries and lemmas, cited results excepted).
They are frozen over several statements pull requests (AGENTS.md §6.1, at most about 800 lines of
Lean each). The first one (this table's first version) adds the definitions of Sections 2–4 that do
not involve the learners, their checks, and the statements of Lemmas `lem:boundary` and `lem:path`.
The rows marked "not yet frozen" are frozen by the next ones; the learners `FEML` and `BSP`
(Definitions `def:mle`, `def:feml`, `def:bsp`) and the definitions of the appendices come with them.

| Label | Kind | Lean name | Notes |
|---|---|---|---|
| def:instance | definition | Incognita.BatchedBandits.unitLaws, Incognita.BatchedBandits.unitBandits, Bandits.gap, Bandits.bestArm | reused from P006 and LML; $\mathcal M$ = `unitLaws`, $\mathcal P$ = `unitBandits α`, $\mu_b(\theta)$ = `(θ b)[id]`, $\Delta_b$ = `gap θ b`, $a^\star(\theta)$ = `bestArm θ` |
| def:kinf | definition | InformationTheory.klDiv, LMLExplore.klBer, LMLExplore.Bandits.dInf | reused (Mathlib, LMLExplore), as in P006; $\mathrm{Ber}(p)$ = `bernoulliMeasure 1 0 p` |
| def:learner | definition | Learning.Algorithm, Learning.trajMeasure, Learning.pullCount | reused (LML), as in P006; $R_\theta(t)$ written `∑ b, gap θ b * ∫ ω, pullCount IT.action b t ω ∂(trajMeasure alg (Environment.bandit θ))` |
| ass:class | assumption | Incognita.BatchedBandits.IsStructuredClass | new |
| def:gl | definition | Incognita.BatchedBandits.confusing, Incognita.BatchedBandits.structuredConstant, Incognita.BatchedBandits.sameOptLaw | new names over P007's `Incognita.StochasticBandits.alt` and `Incognita.StochasticBandits.gravesLai` (reused) |
| def:boundary | definition | Incognita.BatchedBandits.boundaryAlternatives, Incognita.BatchedBandits.boundaryConstant | new |
| lem:boundary | frozen | Incognita.Statements.P012.boundary_le_structured | (i); proved by `Incognita.P012.boundary_le_structured` (`Incognita/P012/Boundary.lean`), with `Incognita.P012.mem_confusing_of` (the instance λ⁺ of def:boundary(b) is confusing) |
| lem:boundary | frozen | Incognita.Statements.P012.boundary_of_finite | (ii); proved by `Incognita.P012.boundary_of_finite` (one δ > 0 below every positive KL(λ⁰_b, ρ_b), ρ ∈ Θ, instead of the paper's extraction of a pair for infinitely many δ = 1/n) |
| lem:path | frozen | Incognita.Statements.P012.boundary_eq_structured_of_path | proved by `Incognita.P012.boundary_eq_structured_of_path` |
| def:grid | definition | Incognita.BatchedBandits.Grid, Incognita.BatchedBandits.Grid.ratio, Incognita.BatchedBandits.Grid.logEnd, Incognita.BatchedBandits.Grid.batchOf | reused from P006; ratio limit $x$: `Tendsto g.ratio atTop (𝓝 x)` |
| def:infomodel | definition | Incognita.BatchedBandits.IsBatched, Incognita.BatchedBandits.InfoModel | reused from P006; $\mathcal M_0$ = `InfoModel 0` |
| def:consistent | definition | Incognita.BatchedBandits.IsConsistentAtBatchEnds | reused from P006 (`gap θ b > 0` is `b ≠ a⋆(θ)` under ass:class) |
| def:kappa | definition | Incognita.BatchedBandits.batchEndConstant | new |
| def:chernoff | definition | Incognita.BatchedBandits.chernoffCoeff | new |
| def:covering | definition | Incognita.BatchedBandits.IsCovering, Incognita.BatchedBandits.allocationCost | new |
| lem:chernoff | lemma | (not yet frozen) | (i)–(iv) |
| thm:main | theorem | (not yet frozen) | (i)–(iii) |
| prop:lower | proposition | (not yet frozen) | (i)–(ii) |
| def:mle | definition | (next statements pull request) | with `FEML` |
| def:feml | definition | (next statements pull request) | |
| thm:upper | theorem | (not yet frozen) | |
| def:two | definition | Incognita.BatchedBandits.twoArmInstance | new; $\Theta_p$ = `{twoArmInstance 0, twoArmInstance p}`, $k_p$ = `Real.log (1 / (1 - p))` inline |
| cor:two | corollary | (not yet frozen) | |
| cor:contrast | corollary | (not yet frozen) | |
| thm:boundary | theorem | (not yet frozen) | |
| def:bernoulli | definition | Incognita.BatchedBandits.bernoulliClass, Incognita.BatchedBandits.meanVec | new |
| cor:bernoulli | corollary | (not yet frozen) | |
| def:regular | definition | Incognita.BatchedBandits.IsRegularIn | new |
| def:bsp | definition | (next statements pull request) | |
| thm:struct-upper | theorem | (not yet frozen) | |
| def:linear | definition | Incognita.BatchedBandits.linearClass | new |
| cor:linear | corollary | (not yet frozen) | |
| def:unimodal | definition | Incognita.BatchedBandits.unimodalClass | new |
| cor:unimodal | corollary | (not yet frozen) | |
| def:lipschitz | definition | Incognita.BatchedBandits.lipschitzClass, Incognita.BatchedBandits.tent | new |
| cor:lipschitz | corollary | (not yet frozen) | |
| def:twolevel | definition | Incognita.BatchedBandits.twoLevelConstant | new |
| lem:twolevel | lemma | (not yet frozen) | (i)–(iv) |
| thm:twolevel | theorem | (not yet frozen) | |
| def:cp | definition | Incognita.BatchedBandits.allLawsConstant | new |
| cor:order | corollary | (not yet frozen) | |
| thm:fluct | theorem | (not yet frozen) | |
| def:qr | definition | Incognita.BatchedBandits.twoArmInstance | $\Theta_{q,r}$ = `{twoArmInstance q, twoArmInstance r}`; $\mathrm{Bh}_{q,r}$ = `chernoffCoeff (1/2) (Ber q) (Ber r)` and $\mathrm{Ch}^\star_{q,r}$ = `⨆ s ∈ [0, 1], chernoffCoeff s …` inline |
| cor:twofull | corollary | (not yet frozen) | |
| cite:GMS19-Lemma1, cite:GMS19-kl, cite:CMP17-thm1, cite:CP14-thm41, cite:MCP14-thm1, cite:INC-P000-thm:lower, cite:INC-P000-thm:main, cite:INC-P000-lem:hoeffding | cited | (not frozen) | cited results are not frozen; the P000 nodes are P000's frozen statements |
| lem:censored | lemma | (not yet frozen) | |
| lem:decomp | lemma | (not yet frozen) | |
| lem:level | lemma | (not yet frozen) | |
| lem:tracking | lemma | (not yet frozen) | |
| lem:mle | lemma | (not yet frozen) | |
| lem:wrong | lemma | (not yet frozen) | |
| lem:sum | lemma | (not yet frozen) | |
| def:tilted | definition | (next statements pull requests) | |
| lem:tilted | lemma | (not yet frozen) | |
| lem:stackQ | lemma | (not yet frozen) | |
| lem:typical | lemma | (not yet frozen) | |
| lem:twoahead | lemma | (not yet frozen) | |
| lem:kinf-ber | lemma | (not yet frozen) | |
| def:bsp-feasible | definition | (next statements pull requests) | |
| lem:bsp-alloc | lemma | (not yet frozen) | |
| lem:bsp-continuity | lemma | (not yet frozen) | |
| def:empmean | definition | (next statements pull requests) | |
| lem:hoeffding-stack | lemma | (not yet frozen) | |
| lem:multi-kl | lemma | (not yet frozen) | |
| lem:bsp-service | lemma | (not yet frozen) | |
| lem:bsp-grid | lemma | (not yet frozen) | |
| lem:bsp-leader | lemma | (not yet frozen) | |
| lem:bsp-good | lemma | (not yet frozen) | |
| lem:bsp-decomp | lemma | (not yet frozen) | |
| lem:affine-regular | lemma | (not yet frozen) | |
| lem:fluct | lemma | (not yet frozen) | |
| lem:midpoint | lemma | (not yet frozen) | |

### Checks of the definitions (`Incognita/P012/Checks.lean`)

| Definition | Witness | Known case | Exclusion |
|---|---|---|---|
| `IsStructuredClass` | `isStructuredClass_twoInstance` ($\Theta_p$, $p\in(1/2,1)$) | | `not_isStructuredClass_twoArmInstance_half` (two optimal arms) |
| `confusing` | `twoArmInstance_mem_confusing` ($\theta^p\in\Lambda(\theta^\circ)$) | | `not_mem_confusing_self` |
| `structuredConstant` | `structuredConstant_eq_zero_of_confusing_eq_empty` | `div_klDiv_le_structuredConstant` (Lai–Robbins constraint) | `structuredConstant_twoInstance_ne_zero` |
| `boundaryAlternatives` | | | `boundaryAlternatives_singleton` (a single instance has none) |
| `boundaryConstant` | `boundaryConstant_eq_zero_of_eq_empty` | | |
| `twoLevelConstant` | `twoLevelConstant_eq_zero_of_eq_empty` | | |
| `allLawsConstant` | | `allLawsConstant_eq_zero_of_forall_gap_eq_zero` (no sub-optimal arm) | |
| `chernoffCoeff` | | `chernoffCoeff_self` ($\mathrm{Ch}_s(P,P)=0$); `chernoffCoeff_eq_mul_renyiDiv` ($\mathrm{Ch}_s(P,Q)=(1-s)R_s(Q,P)$, $s\in[0,1)$) and `chernoffCoeff_eq_mul_renyiDiv_one_sub` ($\mathrm{Ch}_s(P,Q)=s\,R_{1-s}(P,Q)$, $s\in(0,1]$), Statlib's Rényi divergence `renyiDiv`; `chernoffCoeff_half` ($\mathrm{Ch}_{1/2}=-\log$ of Tau Ceti's `hellingerAffinity`) | |
| `IsCovering` | `isCovering_singleton` | | `not_isCovering_zero_twoInstance` |
| `allocationCost` | | `allocationCost_twoArmInstance_zero` ($c_w(\theta^\circ)=w_2/2$) | |
| `batchEndConstant` | | `batchEndConstant_le` ($\kappa$ is at most the constant of each admissible learner) | |
| `bernoulliClass` | `twoArmInstance_mem_bernoulliClass` | | `twoArmInstance_zero_not_mem_bernoulliClass` ($\theta^\circ\notin\Theta_{\mathrm B}$) |
| `linearClass` | `twoArmInstance_mem_linearClass` (canonical features of $\mathbb R^2$) | | |
| `unimodalClass` | | `unimodalClass_top` (complete graph: $\Theta_{\mathrm U}=\Theta_{\mathrm B}$) | |
| `lipschitzClass` | | `lipschitzClass_discrete` ($d=1$ off the diagonal, $L=1$: $\Theta_{\mathrm{Lip}}=\Theta_{\mathrm B}$) | |
| `tent` | | `tent_self` ($\tau^c_c=m^\star$) | |
| `IsRegularIn` | `isRegularIn_of_forall_bestArm_eq` | | |

Non-vacuity of the frozen statements: `Incognita/P012/Witnesses.lean` (`<name>_satisfiable`).

## Modelling decisions

1. **Arms, instances, means** (as in P006 and P000). Arms are a type `α` with `[Fintype α]`, the
   discrete σ-algebra (`[MeasurableSingletonClass α]` where kernels are built), and $K\ge2$ written
   `[Nontrivial α]` in the statements (it gives the `Nonempty α` that `bestArm` needs). An instance
   is a kernel `θ : Kernel α ℝ`; a family of laws indexed by the arms (an alternative at the
   boundary $\lambda^0$, which need not be in $\Theta$) is a kernel too. The mean of a law is
   `Q[id]`, $\Delta_b(\theta)$ is LML's `gap θ b`, $m^\star(\theta)$ is `⨆ a, (θ a)[id]`, the mean
   vector $\mu(\theta)$ is `meanVec θ`.
2. **Assumption `ass:class`** is `IsStructuredClass Θ`: `Θ ⊆ unitBandits α` and every instance of
   `Θ` has an arm `a` with `0 < gap θ b` for every `b ≠ a`. The optimal arm $a^\star(\theta)$ is
   LML's `bestArm θ`, which is that arm under the assumption (`bestArm_eq_of_forall_gap_pos`).
   Definitions that the paper states for $\theta\in\Theta$ under the assumption are total in Lean
   (they take any `θ`); the statements add `θ ∈ Θ` and `IsStructuredClass Θ`.
3. **Confusing instances and $C(\theta)$: reuse of P007.** P007 defines, for any class `E`, the
   alternatives `alt E ν` (instances of `E` in which no optimal arm of `ν` is optimal) and the
   Graves–Lai constant `gravesLai E ν`. P012's $\Lambda(\theta)$ adds the condition
   $\lambda_{a^\star(\theta)}=\theta_{a^\star(\theta)}$, so it is `alt (sameOptLaw Θ θ) θ` with
   `sameOptLaw Θ θ = {λ ∈ Θ | λ (bestArm θ) = θ (bestArm θ)}`, and $C(\theta)$ is
   `gravesLai (sameOptLaw Θ θ) θ`. Under `ass:class`, "no optimal arm of $\theta$ is optimal in
   $\lambda$" is $a^\star(\lambda)\ne a^\star(\theta)$. P007's weights range over $[0,\infty]$ and
   the paper's over $[0,\infty)$: the value is the same, since the weight of $a^\star(\theta)$
   meets no constraint ($\mathrm{KL}(\theta_a,\lambda_a)=0$ for every confusing $\lambda$) and an
   infinite weight on another arm costs $\infty$ ($\Delta_b>0$); P007's proved
   `Incognita.P007.gravesLai_reduction` is the finite-weight formula.
4. **The other linear programs** ($C_\partial$, $C_x$) are new, with finite weights `η : α → ℝ≥0`
   as in the paper, values in `ℝ≥0∞`, `0 · ∞ = 0` and `inf ∅ = ∞` (those of `ℝ≥0∞`, which are the
   paper's). Real right-hand sides ($x$, $x^2$, $\delta$) enter through `ENNReal.ofReal`.
   $C_{\mathcal P}$ is `∑` over the arms with `0 < gap θ b` of `ofReal (gap θ b) / dInf unitLaws
   (θ b) m⋆`, in `ℝ≥0∞`.
5. **Alternatives at the boundary.** `boundaryAlternatives Θ θ` is the set of kernels `λ⁰` with
   `λ⁰ b ∈ unitLaws` for every `b`, conditions (a) and (b) of Definition `def:boundary` written
   literally, `δ : ℝ` with `0 < δ`; "$a^\star(\lambda^-)=a$" is `bestArm λ⁻ = bestArm θ`.
6. **Chernoff coefficients.** `chernoffCoeff s P Q` uses Mathlib's `rnDeriv` with respect to
   `P + Q` (values in `ℝ≥0∞`) and the lower integral over `{p > 0, q > 0}`; `-log 0 = ∞` is the
   case `I = 0`, otherwise `ENNReal.ofReal (-log I)` (for probability measures `I ∈ (0, 1]`, so the
   clamping of `ofReal` never acts). Defined on any measurable space. It is not Statlib's Rényi
   divergence `renyiDiv` itself, which needs a case split at each endpoint of $[0,1]$: for
   probability measures $\mathrm{Ch}_s(P,Q)=(1-s)R_s(Q,P)$ on $[0,1)$ and $s\,R_{1-s}(P,Q)$ on
   $(0,1]$ (`chernoffCoeff_eq_mul_renyiDiv`, `chernoffCoeff_eq_mul_renyiDiv_one_sub`), and
   $\mathrm{Ch}_{1/2}$ is $-\log$ of Tau Ceti's `hellingerAffinity` (`chernoffCoeff_half`).
7. **Covering allocations.** `w : α → ℝ≥0`; the ordered pairs with
   $a^\star(\theta)\ne a^\star(\lambda)$ are written with `bestArm`; the sum is in `ℝ≥0∞`
   ($\mathrm{Ch}_s$ may be $\infty$; $0\cdot\infty=0$). The cost $c_w(\theta)$ is real.
8. **$\kappa(\theta)$.** `batchEndConstant Θ g θ` is the infimum over `alg : Algorithm Unit α ℝ`
   with `IsBatched alg g ∧ IsConsistentAtBatchEnds alg g Θ` of the `limsup` in `ℝ≥0∞` of
   `ofReal (R_θ(t_ℓ) / log t_ℓ)`. Taking the ratio in `ℝ≥0∞` avoids the junk values of
   `Filter.limsup` in `ℝ` (AGENTS.md §6.5); the ratio is nonnegative for `ℓ ≥ 1`, and `ℓ = 0`
   (`t_0 = 0`) does not matter for a `limsup`. $R_\theta(t)=\sum_b\Delta_b\,\mathbb E[N_b(t)]$ is
   written with LML's `pullCount` as in P006's frozen `regret_eq_and_bounds`.
9. **Bernoulli classes.** An instance $(\mathrm{Ber}(m_b))_b$ is LMLExplore's `bernoulliBandit p`
   with `p : α → I`. $\Theta_{\mathrm B}$ is literal (means in $(0,1)$, unique maximiser). The
   linear, unimodal and Lipschitz classes are subsets of $\Theta_{\mathrm B}$ defined by their extra
   condition: for the linear class, a mean vector $(\langle\phi_b,\beta\rangle)_b$ with $\beta\in D$
   (`EuclideanSpace ℝ (Fin d)`, `inner ℝ`); the paper's conditions on $D$ (non-empty, open,
   convex, inner products in $(0,1)$) and on the distance (a metric, $L>0$) will be hypotheses of
   the statements, under which the sets are the paper's. The unimodal path is a
   `Relation.TransGen` chain of "adjacent in `G` and smaller mean" ending at `bestArm θ` (a
   `SimpleGraph` has no loops).
10. **Regularity.** Closures are taken in `α → ℝ` instead of $[0,1]^{\mathcal A}$; both sets lie in
    the closed set $[0,1]^{\mathcal A}$, so the closures coincide.
11. **The two-instance classes.** Arms `Bool`: arm 1 of the paper is `true`, arm 2 is `false`.
    `twoArmInstance q` is $(\mathrm{Ber}(1/2),\mathrm{Ber}(q))$, so
    $\Theta_p$ = `{twoArmInstance 0, twoArmInstance p}` and $\Theta_{q,r}$ =
    `{twoArmInstance q, twoArmInstance r}`.
12. **Ratio limit** (Definition `def:grid`): `Tendsto g.ratio atTop (𝓝 x)` with `1 ≤ x`, as in
    P000's frozen statements; grids are `Grid (Fintype.card α)`.

## Back-translations

### `Incognita.Statements.P012.boundary_le_structured` (lem:boundary (i))

From the Lean alone: let `α` be a finite type with at least two elements and `Θ` a set of
kernels from `α` to `ℝ` all of whose members have laws on `[0, 1]` with largest mean `< 1` and
a unique arm of largest mean. For every `θ ∈ Θ`, the infimum of `∑_b η_b Δ_b(θ)` over finite
nonnegative weights `η` with `∑_b η_b KL(θ_b, λ⁰_b) ≥ 1` for every alternative at the boundary
`λ⁰` of `θ` is at most P007's Graves–Lai constant of `θ` in the class of the instances of `Θ` that
give the best arm of `θ` its law (alternatives: those in which the best arm of `θ` is not optimal).

Difference with the paper's node: none in content; the paper's $C(\theta)$ (finite weights) equals
`structuredConstant Θ θ` under the hypotheses (modelling decision 3).

### `Incognita.Statements.P012.boundary_of_finite` (lem:boundary (ii))

From the Lean alone: under the same hypotheses on `Θ`, if moreover `Θ` is a finite set, then for
every `θ ∈ Θ` the set `boundaryAlternatives Θ θ` is empty and `boundaryConstant Θ θ = 0`.

Difference with the paper's node: none.

### `Incognita.Statements.P012.boundary_eq_structured_of_path` (lem:path)

From the Lean alone: under the same hypotheses on `Θ`, let `θ ∈ Θ`, and assume that for every
confusing instance `λ` of `θ` there is an alternative at the boundary `λ⁰` with
`KL(θ_b, λ⁰_b) ≤ KL(θ_b, λ_b)` for every arm `b`. Then `boundaryConstant Θ θ =
structuredConstant Θ θ`.

Difference with the paper's node: none (the paper's hypothesis, conclusion and quantifiers are
kept; $C$ as in modelling decision 3).

## Open problems

None so far.
