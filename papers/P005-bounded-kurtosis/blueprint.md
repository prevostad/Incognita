# Blueprint of P005-bounded-kurtosis

Lean names of the paper's nodes. Statuses are computed by the audit, not stored here.

The formalisation is split (AGENTS.md §6.1; role `formalize-statements`, Size): the paper has 28
results to freeze (4 with six, four, four and three items), about 60 frozen statements, far beyond
one pull request. The first statements pull request (this one) adds the definitions with their
checks and catalogue entries, and no frozen statement. The next ones freeze every result, in this
order (see Open problems for the reason of the order):

1. the information function and the concentration: `prop:dual`, `prop:kinfty`,
   `prop:regularity`, `cor:largegap`, `lem:index`, `thm:deviation`, `cor:confseq`, `lem:escape`;
2. the appendix lemmas on $\mathcal K$: `lem:G`, `lem:repr`, `lem:strict`, `lem:lsc`, `lem:lambda`,
   `lem:weak`, `lem:finite`, `lem:alllaws`, `lem:mixkl`, `lem:atom`, `lem:mixture`,
   `lem:expansion`, `lem:tail`, `lem:mixbound`;
3. the regret: `thm:main`, `cor:exact`, `lem:decomp`, `lem:termA`, `lem:termB`, `lem:termC`.

| Label | Kind | Lean name | Notes |
|---|---|---|---|
| def:laws | definition | InformationTheory.klDiv, MeasureTheory.integral, ProbabilityTheory.variance, Incognita.StochasticBandits.kurtosis | reused: a law is a `Measure ℝ` with `[IsProbabilityMeasure P]`; $m(P)$ is `P[id]` (`∫ x, x ∂P`), $\sigma^2(P)$ is `variance id P`, $\sigma(P)$ is `√(variance id P)`, $\mathrm{kurt}(P)$ is `kurtosis P` (P007); $\mathrm{KL}$ is Mathlib's `klDiv`, in `ℝ≥0∞` ($+\infty$ without absolute continuity) |
| def:bandit | definition | Learning.Algorithm, Learning.trajMeasure, Learning.Environment.bandit, Learning.pullCount, Bandits.regret, LMLExplore.Bandits.IsConsistent | reused (LML, LMLExplore), as in P004 and P007; the stack $X_{a,j}$ is LML's array model (`rewardByCount`), $\hat P_{a,s}$ LMLExplore's `empiricalKernel s ω a`; consistency over $\mathcal D^\alpha$ is `IsConsistent alg (productClass fun _ ↦ D)` |
| def:kinfD | definition | LMLExplore.Bandits.dInf | reused: $\mathcal K_{\inf}(P,\mu;\mathcal D)$ = `dInf D P μ` (strict inequality, `inf ∅ = ∞`, in `ℝ≥0∞`) |
| def:class | definition | Incognita.StochasticBandits.kurtosisLaws | reused (P007): $\mathcal H_\kappa$ = `kurtosisLaws κ`; $\mathcal H^<_\kappa$ is written `{P ∈ kurtosisLaws κ | kurtosis P < κ}` where it is used |
| def:kinf | definition | LMLExplore.Bandits.dInf | reused: $\mathcal K(P,\mu)$ = `dInf (kurtosisLaws κ) P μ`; $\mathcal K^{\ge}(P,\mu)$ is written `⨅ Q ∈ {Q ∈ kurtosisLaws κ | μ ≤ Q[id]}, klDiv P Q` where it is used, as P004's `kinf_eq_inf_ge` |
| def:normalised | definition | Incognita.StochasticBandits.kurtQuartic, Incognita.StochasticBandits.normalisedKurtosisLaws, Incognita.StochasticBandits.normalisedKinf | new (`Incognita/StochasticBandits/KurtosisDual.lean`); $\tau_{c,s}P$ is written `P.map (fun x ↦ (x - c) / s)` where it is used |
| def:dualset | definition | Incognita.StochasticBandits.kurtDualIntegrand, Incognita.StochasticBandits.kurtDualSet, Incognita.StochasticBandits.kurtDualHalfWidth | new (same file); $\lambda\in\mathbb R^2$ is a pair `lam : ℝ × ℝ` |
| def:kinfty | definition | Incognita.StochasticBandits.kurtLargestAtom, Incognita.StochasticBandits.kurtKinfInfty | new (same file), real-valued; compared with $\mathcal K$ through `ENNReal.ofReal` |
| def:algorithm | definition | Incognita.StochasticBandits.IsKLUCBKurt, Incognita.StochasticBandits.klucbKurtIndex, Incognita.StochasticBandits.klucbKurtThreshold | new (`Incognita/StochasticBandits/KLUCBKurt.lean`); "KL-UCB-Kurt with any order of the first pulls and any tie rule" is `IsKLUCBKurt κ alg` |
| (prop:dual(iv)) | definition | Incognita.StochasticBandits.kurtDualObjective | new (`KurtosisDual.lean`): $\mathbb E_R\log h_\lambda(Y)\in[-\infty,\infty)$, in `EReal`; it is the paper's notation, not a node |
| cite:LS-16.2 | cited | (not frozen) | LMLExplore has the consistent form (`eventually_mul_log_le_integral_pullCount_of_isConsistent`, `eventually_mul_log_le_integral_regret_of_isConsistent`) |
| prop:dual | frozen | (next statements pull request) | items (i)–(vi) |
| prop:kinfty | frozen | (next statements pull request) | items (i)–(iv) |
| prop:regularity | frozen | (next statements pull request) | items (i)–(iii) |
| cor:largegap | frozen | (next statements pull request) | |
| lem:index | frozen | (next statements pull request) | items (i)–(iii); (i) includes the existence of a learner with `IsKLUCBKurt κ alg` (the paper's "a well-defined algorithm") |
| thm:main | frozen | (third statements pull request) | items (i)–(ii) |
| cor:exact | frozen | (third statements pull request) | items (i)–(iv) |
| thm:deviation | frozen | (next statements pull request) | items (i)–(ii) |
| cor:confseq | frozen | (next statements pull request) | |
| lem:escape | frozen | (next statements pull request) | |
| cite:L17-thm2 | cited | (not frozen) | compared with, not used |
| cite:L17-thm9 | cited | (not frozen) | compared with, not used |
| cite:AJK21-cor2 | cited | (not frozen) | compared with, not used |
| cite:PA26-thm3.1 | cited | (not frozen) | compared with, not used |
| lem:G | frozen | (second statements pull request) | items (a)–(d) |
| lem:repr | frozen | (second statements pull request) | |
| lem:strict | frozen | (second statements pull request) | items (a)–(b) |
| lem:lsc | frozen | (second statements pull request) | |
| lem:lambda | frozen | (second statements pull request) | items (a)–(d) |
| lem:weak | frozen | (second statements pull request) | |
| lem:finite | frozen | (second statements pull request) | |
| lem:alllaws | frozen | (second statements pull request) | |
| lem:mixkl | frozen | (second statements pull request) | |
| lem:atom | frozen | (second statements pull request) | |
| lem:mixture | frozen | (second statements pull request) | |
| lem:expansion | frozen | (second statements pull request) | |
| lem:tail | frozen | (second statements pull request) | |
| lem:decomp | frozen | (third statements pull request) | |
| lem:termA | frozen | (third statements pull request) | |
| lem:termB | frozen | (third statements pull request) | |
| lem:termC | frozen | (third statements pull request) | |
| lem:mixbound | frozen | (second statements pull request) | |

## Modelling decisions

1. **Laws, moments and the class.** A law is a `Measure ℝ` with `[IsProbabilityMeasure P]`; the
   mean is the Bochner integral `P[id]`, as in LMLExplore's `dInf` and LML's `gap`. The class
   $\mathcal H_\kappa$ and the kurtosis are P007's `kurtosisLaws κ` and `kurtosis` (roadmap
   StochasticBandits, planned name `kurtosisLaws κ`), reused, not redefined: the finite fourth moment
   is `Integrable (fun x ↦ x ^ 4) P`, the variance Mathlib's `variance id P`. The strict class
   $\mathcal H^<_\kappa$, used by two nodes only (`lem:strict`(b), `cor:exact`(iv)), is written
   inline, `{P ∈ kurtosisLaws κ | kurtosis P < κ}`.
2. **$\mathcal K$ and $\mathcal K^{\ge}$.** $\mathcal K(P,\mu)$ is LMLExplore's
   `dInf (kurtosisLaws κ) P μ` (strict inequality on the mean, `inf ∅ = ∞`, in `ℝ≥0∞`), as the
   roadmap asks; no new definition. The non-strict $\mathcal K^{\ge}$ appears in three nodes
   (`prop:dual`(i), `lem:repr`, `lem:strict`(a)) and is written inline,
   `⨅ Q ∈ {Q ∈ kurtosisLaws κ | μ ≤ Q[id]}, klDiv P Q`, as P004's frozen `kinf_eq_inf_ge`. The value
   at infinity is real (`kurtKinfInfty κ`); a comparison with $\mathcal K$ is written with
   `ENNReal.ofReal (kurtKinfInfty κ)`. A real subtraction such as
   $\mathcal K(\hat P_n,\mu-\delta)\le\mathcal K(P,\mu)-\varepsilon$ will be written
   `dInf … + ENNReal.ofReal ε ≤ dInf …` (never with the truncated subtraction of `ℝ≥0∞`).
3. **The normalised class and its information function.** `normalisedKurtosisLaws κ` is $\mathcal G$
   with the fourth moment as in `kurtosisLaws` (`Integrable (fun y ↦ y ^ 4) Q`) and the mean and
   $\int\varphi_\kappa\,dQ$ as Bochner integrals: under the integrability of $y^4$ these are the
   paper's integrals. `normalisedKinf κ R` is $\mathcal K_{\mathcal G}(R)$, an infimum in `ℝ≥0∞`
   of `klDiv R Q` over $Q\in\mathcal G$, the shape of `dInf`; since every law of $\mathcal G$ has
   mean $0$, it is `dInf (normalisedKurtosisLaws κ) R m` for every `m < 0`
   (`normalisedKinf_eq_dInf`), and it is kept as a definition because the paper names it. For
   $\kappa>0$, $\mathcal G\subseteq\mathcal H_\kappa$ (`normalisedKurtosisLaws_subset_kurtosisLaws`,
   the inclusion part of `prop:dual`(ii), which the frozen statement can use). The image law
   $\tau_{c,s}P$ is `P.map (fun x ↦ (x - c) / s)`, not a definition.
4. **The dual set.** $\lambda=(\lambda_1,\lambda_2)$ is a pair `lam : ℝ × ℝ` (`lam.1`, `lam.2`), so
   that `kurtDualSet κ : Set (ℝ × ℝ)` carries Mathlib's topology and Lebesgue measure (`volume`) for
   `int Λ`, its compactness, and the uniform law on $\Lambda$ of `lem:mixbound` (to be written
   `(volume (kurtDualSet κ))⁻¹ • volume.restrict (kurtDualSet κ)`). The half-width
   `kurtDualHalfWidth κ λ₂` is a real infimum over the subtype `Set.Ioi 0`; the function is bounded
   below for $\lambda_2\ge0$ (the paper's range: it tends to $+\infty$ at $0^+$ and at $\infty$ when
   $\lambda_2>0$, and it is positive when $\lambda_2=0$), so the real infimum is the paper's.
5. **The dual objective** $\mathbb E_R\log h_\lambda(Y)$ (`kurtDualObjective κ R lam`) is in `EReal`,
   as P004's `dualObjective`, which is its special case $\lambda_2=0$
   (`kurtDualObjective_snd_eq_zero`: `kurtDualObjective κ R (λ₁, 0) = dualObjective R 0 (-λ₁)`):
   the lower integral of the positive part of $\log h_\lambda$ minus the
   lower integral of its negative part, the logarithm of a nonpositive number counting as $-\infty$
   (the paper's $\log0=-\infty$). The paper uses it where it is well defined: when
   $\mathbb E_R\log(1+|Y|)<\infty$ and $\lambda\in\Lambda$ the positive part is integrable
   ($h_\lambda\le C_\Lambda(1+y^4)$, `lem:lambda`(d)), and for $\lambda\in\mathrm{int}\,\Lambda$ the
   negative part is ($\inf h_\lambda>0$, `lem:lambda`(c)), so that the value is $+\infty$ exactly when
   $\mathbb E_R\log(1+|Y|)=\infty$, as `prop:dual`(iv) says. `EReal`'s convention $\top-\top=\bot$ is
   reached only when both parts are infinite, a case the paper does not use. The finitely supported
   $\Phi(\lambda)=\sum_ip_i\log h_\lambda(y_i)$ of `lem:finite` is this objective at
   $R=\sum_ip_i\delta_{y_i}$.
6. **Instances and learners**, as in P004 and P007: arms a `Fintype α` with `[Nontrivial α]` for
   $K\ge2$, `[DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]`; an instance is
   `ν : Kernel α ℝ` with `[IsMarkovKernel ν]` and `∀ a, ν a ∈ kurtosisLaws κ`; a learner is an LML
   `Algorithm Unit α ℝ`, run by `trajMeasure alg (Environment.bandit ν)`. The paper numbers rounds
   from 1 and $N_a(T)$ counts the pulls of the rounds $1,\dots,T$: this is LML's
   `pullCount IT.action a T` (rounds $0,\dots,T-1$), the same number. The paper's arm of round $t+1$
   is chosen at the end of round $t$: it is the policy of the Lean round $n=t$, which sees the
   history of $t$ rounds; so the paper's $g(t,N_a(t))$ is `klucbKurtThreshold n (pullCount' n h a)`.
7. **KL-UCB-Kurt and its order and tie rules.** The paper's "the order of the first $K$ pulls and the
   tie rule are arbitrary (measurable); the results hold for all of them" is "every `alg` with
   `IsKLUCBKurt κ alg`": after every history in which some arm has not been pulled, the policy gives
   mass 1 to the arms not yet pulled (rounds $1,\dots,K$ of Algorithm `alg:kucb`, in any order, which
   may depend on the history and randomise); after every history in which every arm has been pulled,
   it gives mass 1 to the arms of maximal `klucbKurtIndex κ n h` (rounds $t+1$, $t\ge K$, ties
   broken by the policy). On the histories a learner produces, "some arm not yet pulled" is $n<K$,
   as in the paper. The condition "every arm pulled" is used instead of $n\ge K$ so that both sets
   are nonempty after every history (a learner with the property can exist, see Open problems); a
   plain argmax of an index equal to $+\infty$ for the unpulled arms would not do, because by
   `lem:index`(ii) an arm pulled once also has the index $+\infty$ (forced exploration:
   $\mathcal K_\infty(\kappa)<\log2<g$), so it would allow a second pull of an arm before the first
   pull of another, unlike Algorithm `alg:kucb`.
8. **The index** is written with the primal $\mathcal K$ of the empirical law, exactly as
   (`eq:index`): `sSup` in `EReal` of the image of
   $\{\mu\in\mathbb R:N_a\mathcal K(\hat P_a,\mu)\le g\}$ (`sup ∅ = ⊥`, the paper's
   $\sup\emptyset:=-\infty$), with $N_a\mathcal K$ in `ℝ≥0∞` ($N\cdot\infty=\infty$ for $N\ge1$) and
   $\hat P_a$ LMLExplore's `empiricalLaw` of the rewards of $a$ in the history. Unlike P004's
   `imedKinf` (decision 5 of P004), no dual formula replaces $\mathcal K$ in the index: the dual
   formula of this paper (`eq:dual`) is an infimum over $(c,s)$ of a supremum over $\lambda$, and
   its countable reduction is not a statement of the paper; the primal form is the paper's own, and
   its measurability is the paper's `lem:index`(i) (upper semicontinuity of the empirical $\mathcal K$),
   which will be frozen with the existence of a learner `IsKLUCBKurt κ alg`. The value `⊤` for an arm
   not yet pulled is not used by `IsKLUCBKurt`.
9. **The threshold** `klucbKurtThreshold t n` is (`eq:threshold`) for natural numbers, with
   `max t 3` cast to `ℝ`; it is at least 1 (`klucbKurtThreshold_ge_one`).
10. **Weak topology.** Statements about weak convergence and weak compactness (`prop:dual`(ii),
    `prop:regularity`(i), `lem:lsc`, `lem:escape`) will use Mathlib's `ProbabilityMeasure ℝ` with its
    topology of weak convergence, which is the paper's (convergence of $\int f\,dP$ for bounded
    continuous $f$).

## Back-translations

None yet: this pull request freezes no statement.

## Open problems

- None of the nodes seems false or ill-posed so far: the definitions follow the paper's.
- **Non-vacuity of the statements about KL-UCB-Kurt.** The hypotheses of `thm:main`, `cor:exact`(ii),
  `lem:decomp` and `lem:termA`–`lem:termC` include a learner with `IsKLUCBKurt κ alg` and at least two
  arms. Such a learner needs a measurable index (an LML policy is a measurable kernel), which is the
  paper's `lem:index`(i): the empirical $\mathcal K$ is upper semicontinuous, hence Borel. The library
  has no such learner yet (with one arm, the constant learner is one:
  `isKLUCBKurt_const_of_subsingleton`). Hence the order above: `lem:index` is frozen in the next
  statements pull request, with trivial witnesses; the statements about the learner come last, so that
  `prove` can prove `lem:index`(i) first and their witnesses are unconditional; otherwise they take
  the existence of the learner as a hypothesis, as P004's `ufc_lower_bound_satisfiable`. The same
  holds for `cor:exact`(i), whose hypothesis is a learner consistent over $\mathcal H_\kappa^\alpha$.
