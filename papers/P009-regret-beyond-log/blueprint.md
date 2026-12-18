# Blueprint of P009-regret-beyond-log

Lean names of the paper's nodes. Statuses are computed by the audit, not stored here.

The definitions of the model and of the classes are in
`Incognita/StochasticBandits/ExpFamilyClasses.lean`, the index learners of Section 3 in
`Incognita/StochasticBandits/SecondOrderIndices.lean`. The frozen statements come in the next
statements pull requests (Size rule of `formalize-statements`); their rows say "(next statements
pull request)" until then.

| Label | Kind | Lean name | Notes |
|---|---|---|---|
| def:family | definition | Incognita.StochasticBandits.IsParameterSet | the family is LMLExplore's `Measure.expFamily 𝔪 id`; `ψ` is `cgf id 𝔪`, `Θ` is `interior (integrableExpSet id 𝔪)`, `I(θ, λ)` is Mathlib's `klDiv` (decision 1) |
| def:model | definition | Incognita.StochasticBandits.expFamilyBandit, Incognita.StochasticBandits.expFamilyKinf, Incognita.StochasticBandits.expFamilyClass | learners, runs, counts and regret reused from P007 / LML (decisions 2–4) |
| def:values | definition | Incognita.StochasticBandits.uniformClass, Incognita.StochasticBandits.uniformClassAnytime | decision 5 |
| def:sc | definition | Incognita.StochasticBandits.SatisfiesPointwiseBound, Incognita.StochasticBandits.SatisfiesPointwiseBoundAnytime; `𝒮_C(𝒜')` reused: Incognita.StochasticBandits.IsUniformlySuperFastConvergentFamily, Incognita.StochasticBandits.IsUniformlySuperFastConvergent on `expFamilyClass 𝔪 𝒜'` | reused from P007 (`def:ufc`), decision 6 |
| def:price | definition | Incognita.StochasticBandits.polyConstClass, Incognita.StochasticBandits.polyConstClassAnytime | decision 7 |
| alg:klucb | definition | Incognita.StochasticBandits.IsIndexPolicy with Incognita.StochasticBandits.klIndex, Incognita.StochasticBandits.glrIndex and Incognita.StochasticBandits.constantLevel (`β = 3/2`) | decision 8; `eq:index-glr` is `glrIndex` |
| alg:ucb2l | definition | Incognita.StochasticBandits.IsIndexPolicy with Incognita.StochasticBandits.gaussianIndex and Incognita.StochasticBandits.ucb2lLevel (Incognita.StochasticBandits.ucb2lHighLevel, Incognita.StochasticBandits.ucb2lDropCount, Incognita.StochasticBandits.ucb2lDrop, Incognita.StochasticBandits.ucb2lFun) | decisions 8, 9 |
| alg:ucba | definition | Incognita.StochasticBandits.IsIndexPolicy with Incognita.StochasticBandits.gaussianIndex and Incognita.StochasticBandits.anytimeLevel | `eq:level` is `anytimeLevel` |
| alg:ucbr | definition | Incognita.StochasticBandits.IsIndexPolicy with Incognita.StochasticBandits.gaussianIndex and Incognita.StochasticBandits.raisedLevel (`β = 1/2`) | `eq:raise` is `raisedLevel` |
| alg:klucbr | definition | Incognita.StochasticBandits.IsIndexPolicy with Incognita.StochasticBandits.klIndex and Incognita.StochasticBandits.raisedLevel (`β = 1/2`) | |
| alg:ma3 | definition | Incognita.StochasticBandits.IsIndexPolicy with Incognita.StochasticBandits.gaussianIndex and Incognita.StochasticBandits.ma3Level (Incognita.StochasticBandits.ma3Plateau) | `K = Fintype.card α` |
| alg:ucbc | definition | Incognita.StochasticBandits.IsIndexPolicy with Incognita.StochasticBandits.gaussianIndex and Incognita.StochasticBandits.constantLevel | |
| alg:ucbp | definition | Incognita.StochasticBandits.IsIndexPolicy with Incognita.StochasticBandits.gaussianIndex and Incognita.StochasticBandits.ucbpLevel | |
| thm:main | frozen | (next statements pull request) | parts (i)–(iv) |
| thm:ma3 | frozen | (next statements pull request) | parts (i)–(ii) |
| prop:fixed | frozen | (next statements pull request) | parts (i)–(iii) |
| thm:sc | frozen | (next statements pull request) | parts (i)–(iv) |
| thm:price | frozen | (next statements pull request) | parts (i)–(iii) |
| lem:stack-U | frozen | (next statements pull request) | |
| lem:stopping | frozen | (next statements pull request) | |
| lem:mixture | frozen | (next statements pull request) | |
| lem:maximal | frozen | (next statements pull request) | |
| cor:maximal | frozen | (next statements pull request) | |
| lem:robbins | frozen | (next statements pull request) | |
| thm:lower | frozen | (next statements pull request) | |
| lem:explosion | frozen | (next statements pull request) | |
| lem:ghosts | frozen | (next statements pull request) | |
| thm:hk-upper | frozen | (next statements pull request) | |
| lem:reduction | frozen | (next statements pull request) | |
| lem:glr-index | frozen | (next statements pull request) | |
| lem:mills | frozen | (next statements pull request) | |
| lem:sum-failures | frozen | (next statements pull request) | |
| lem:blocks-kl | frozen | (next statements pull request) | |
| lem:normal-kl | frozen | (next statements pull request) | |
| lem:2a-gauss-mixture | frozen | (next statements pull request) | |
| lem:2a-sums | frozen | (next statements pull request) | |
| thm:anytime-upper | frozen | (next statements pull request) | |
| lem:decomposition | frozen | (next statements pull request) | |
| lem:crossing | frozen | (next statements pull request) | |
| lem:3-pstar | frozen | (next statements pull request) | |
| prop:ucba | frozen | (next statements pull request) | |
| lem:monotone | frozen | (next statements pull request) | |
| lem:decomp-raised | frozen | (next statements pull request) | |
| lem:raised-crossing | frozen | (next statements pull request) | |
| lem:normal-raised | frozen | (next statements pull request) | |
| lem:normal-raised-kl | frozen | (next statements pull request) | |
| lem:raised-crossing-kl | frozen | (next statements pull request) | |
| lem:2b-gauss | frozen | (next statements pull request) | |
| lem:ma3-normal | frozen | (next statements pull request) | |
| lem:blocks | frozen | (next statements pull request) | |
| lem:ma3-blocks | frozen | (next statements pull request) | |
| lem:ma3-tail | frozen | (next statements pull request) | |
| lem:2b-decomp | frozen | (next statements pull request) | |
| prop:sc-empty | frozen | (next statements pull request) | |
| lem:continuity | frozen | (next statements pull request) | |
| lem:mixture-set | frozen | (next statements pull request) | |
| lem:3-unif | frozen | (next statements pull request) | |
| lem:3-pointwise | frozen | (next statements pull request) | |
| lem:2b-pn | frozen | (next statements pull request) | |
| lem:2b-pf | frozen | (next statements pull request) | |
| cite:INC-P007-lem:stack | cited | Incognita.Statements.P007.rewardByCount_stack | the frozen statement of P007 |
| cite:Lor70-thm1 | cited | (not frozen) | Lorden's bound on the overshoot |
| cite:She11-be | cited | (not frozen) | Berry–Esseen bound of Shevtsova |

## Modelling decisions

1. **The family.** `def:family` takes a non-zero σ-finite measure `𝔪` on `ℝ`, not supported on a
   single point. Its members are LMLExplore's `𝔪.expFamily id θ` (the tilt `𝔪.tilted (θ ·)`, of
   density `e^{θx - ψ(θ)}`), `ψ = cgf id 𝔪`, `Θ = interior (integrableExpSet id 𝔪)`, the mean
   `μ(θ) = ψ'(θ)` is the integral of `id` (LMLExplore's `integral_expFamily`) and
   `I(θ, λ) = KL(P_θ, P_λ)` is Mathlib's `klDiv` (LMLExplore's `klDiv_expFamily` gives the Bregman
   form). No new definition: the standing assumptions on `𝔪` become hypotheses of the statements
   (`[SigmaFinite 𝔪] [NeZero 𝔪]` and `∀ c, ¬ id =ᵐ[𝔪] fun _ ↦ c`, LMLExplore's form of "not
   supported on a single point"); the non-emptiness of `Θ` follows from the parameter set. The
   parameter set is the predicate `IsParameterSet 𝔪 A`: a compact interval `Icc a₁ a₂ ⊆ Θ` with
   `a₁ < a₂`, or `𝔪 = gaussianReal 0 1` and `A = univ` (the paper's normalised Gaussian density is
   the law `𝒩(0, 1)`; its family is `𝒩(θ, 1)`, `expFamilyBandit_gaussian`).
2. **Instances.** An instance is `θ : α → ℝ` with `∀ k, θ k ∈ A`; the arms are a type `α` with
   `[Fintype α]`/`[Finite α]`, `[Nontrivial α]` (`K ≥ 2`), `[DecidableEq α]`, `[MeasurableSpace α]`,
   `[MeasurableSingletonClass α]` (roadmap's Lean conventions). The bandit kernel is
   `expFamilyBandit 𝔪 θ` (arm `k` has law `P_{θ_k}`). LMLExplore has no named constructor for it
   in general; its Lai–Robbins bounds use the set `{ν | ∀ a, ν a ∈ 𝔪.expFamily id '' Θ}`, which is
   `expFamilyClass 𝔪 Θ` (`expFamilyClass_interior`). For the Gaussian family it is LMLExplore's
   `gaussianBandit θ 1` (`expFamilyBandit_gaussianReal_eq_gaussianBandit`), so that the Gaussian
   statements can use LMLExplore's results on `gaussianBandit` (`integral_id_gaussianBandit`,
   `hasSubgaussianMGF_gaussianBandit`, `le_integral_regret_gaussianBandit`, its Markov instance). Sub-optimality is the paper's `θ_a < θ⋆`,
   written `θ a < ⨆ k, θ k`; it is equivalent to LML's `0 < gap` since `μ` is increasing.
3. **`𝒦_inf`.** `expFamilyKinf 𝔪 θ a` is LMLExplore's `dInf` on the laws `𝔪.expFamily id '' Θ`
   (the set of `dInf_image_expFamily`), from `P_{θ_a}` at the level `μ⋆ = μ(θ⋆)`, the mean of
   `P_{⨆ k, θ k}`; the strict inequality `μ(λ) > μ⋆` of the paper is that of `dInf`. It is valued in
   `ℝ≥0∞` (roadmap convention); in the bounds it is taken in `ℝ` by `ENNReal.toReal`, harmless since
   it is positive and finite at every sub-optimal arm of an instance in `Θ^K` (and the Gaussian
   value is `Δ_a² / 2`, `expFamilyKinf_gaussian`).
4. **Learners, runs, counts.** A learner is LML's `Algorithm Unit α ℝ` (P007's `def:learner`; the
   paper's internal randomization `U` and maps `f_t` are the policy kernels, as the paper's
   Conventions paragraph says), its run on `ν` is `trajMeasure alg (Environment.bandit ν)` and
   `N_a(T)` is LML's `pullCount IT.action a T`: rounds are numbered from `0` and the count of the
   rounds `0, …, T - 1` is the paper's `N_a(T)` (rounds `1, …, T`), as the paper itself notes. A
   horizon-dependent learner `(π_T)` is `π : ℕ → Algorithm Unit α ℝ` (P007's `def:family`); the
   values `π 0, π 1, π 2` are never used by the classes (`T ≥ T₀ ≥ 3`). The regret
   `R_T = Σ_a Δ_a E[N_a(T)]` is the integral of LML's `regret` (P007's `def:regret`).
5. **Uniform classes.** `uniformClass 𝔪 A c` is the set of `π` with `∃ C, ∃ T₀ ≥ 3, ∀ T ≥ T₀,
   ∀ θ ∈ A^K, ∀ a, θ_a < θ⋆ → E[N_a(T)] ≤ (log T + c log log T + C) / 𝒦_inf + 1`, the quantifiers in
   the paper's order (`C` and `T₀` before the instance). The quantifier over the instance carries
   `∀ [IsMarkovKernel (expFamilyBandit 𝔪 θ)]` (needed by `trajMeasure`), which holds for every
   `θ ∈ A^K` since `A ⊆ Θ` (`isMarkovKernel_expFamilyBandit`; an instance for the Gaussian family),
   so it does not weaken the class. `uniformClassAnytime` is the same bound for one learner at every
   round `t ≥ T₀`. The sets are the paper's `𝒰_c` and `𝒰_c^any`, so "`𝒰_c = ∅`" is
   `uniformClass 𝔪 A c = ∅`.
6. **Pointwise bounds and `𝒮_C`.** `SatisfiesPointwiseBound 𝔪 c π θ a` is (`eq:pointwise`), with
   `C'` and `T' ≥ 3` depending on `θ` and `a`; the hypotheses `θ ∈ (𝒜')^K` and `θ_a < θ⋆` stay in
   the statements. The class `𝒮_C(𝒜')` is P007's `IsUniformlySuperFastConvergentFamily π
   (expFamilyClass 𝔪 𝒜') C` (every `T ≥ 2`, `Δ_a` LML's `gap`) and, for an anytime learner,
   `IsUniformlySuperFastConvergent alg (expFamilyClass 𝔪 𝒜') C`: the paper cites
   [INC-P007, Definition 3.10] for it, so no new definition.
7. **Polynomial constant.** `polyConstClass T₀ c p B` is fixed to the Gaussian family
   (`expFamilyBandit (gaussianReal 0 1) θ`, `θ ∈ ℝ^K`), with `Δ_a^{-p}` the real power
   `gap … a ^ (-p)` (positive base at every sub-optimal arm). The paper's ranges `p ≥ 0`, `B ≥ 0`,
   `T₀ ≥ 3` are hypotheses of the statements, not of the definition.
8. **Algorithms.** Each index policy of Section 3 (`KL-UCB_𝒜`, `UCB-2L`, `UCB-A`, `UCB-R`,
   `KL-UCB-R_𝒜`, `MA-3`, `UCB-C`, `UCB-P`) is "pull every arm once, then an arm of largest index,
   any tie rule independent of the stacks". As P007's `IsHoeffdingUCB`, it is the predicate
   `IsIndexPolicy alg I` on an `Algorithm Unit α ℝ`: after every history, the policy is concentrated
   on the arms of largest index `I n h`; an arm not pulled has the index `⊤`, so every arm is pulled
   once before any is pulled twice (the paper's rounds `1, …, K`), and the tie rule, a function of
   the history and of the internal randomization, is independent of the stacks. A horizon-dependent
   algorithm is `∀ T, IsIndexPolicy (π T) (I_T)`. The Gaussian indices are `gaussianIndex ℓ` with the
   level `ℓ(t, N)` of the algorithm, taken at the round `t = n` (LML's round `n` follows the
   history of `n` rounds, the paper's `H_t` with `t = n`) and the count `N = N_k(t)`; the indices of
   `KL-UCB_𝒜` and `KL-UCB-R_𝒜` are `klIndex`, the restricted index `glrIndex` of (`eq:index-glr`)
   on `𝒜 = [a₁, a₂]` (in the parameter scale, as the paper, which compares the arms by `λ`). With
   the level `log (t + 1)`, `gaussianIndex` is P007's UCB index (`isIndexPolicy_gaussianIndex_log_iff`);
   with the levels `log (1 + (t + 1) log² (t + 1))` and `2 log₊ (T / (K N))` it is the index of
   LMLExplore's `ucbF 1` and `moss 1 T` (`gaussianIndex_eq_ucbFIndex`, `gaussianIndex_eq_mossIndex`),
   and LMLExplore's `indexAlgorithm` gives a learner of every Gaussian index
   (`isIndexPolicy_indexAlgorithm`, `measurable_gaussianIndex`), the witnesses the frozen
   statements on these algorithms will use.
9. **The high level of `UCB-2L`.** The paper defines `ℓ_h` as the solution, larger than
   `log log T - 4 log log log T`, of `T e^{-ℓ} / (4 √π ℓ^{3/2}) = log log T - 4 log log log T - 1`,
   for `log T` large enough. The left-hand side decreases in `ℓ > 0`, so `ucb2lHighLevel T` is the
   infimum of the `ℓ > ucb2lDrop T` at which the left-hand side is at most the right-hand side: the
   solution whenever it exists, a junk value otherwise (the statements on `UCB-2L` hold above a
   threshold only); `ucb2lHighLevel_eq` checks that it is the solution when one exists. `n₁` is
   `Nat.floor` of the paper's expression.

## Back-translations

None yet: this pull request freezes no statement.

## Open problems

None found while stating the definitions.
