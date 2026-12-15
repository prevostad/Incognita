# Blueprint of P005-bounded-kurtosis

Lean names of the paper's nodes. Statuses are computed by the audit, not stored here.

The formalisation is split (AGENTS.md §6.1; role `formalize-statements`, Size): the paper has 28
results to freeze (4 with six, four, four and three items), about 60 frozen statements, far beyond
one pull request. The first statements pull request added the definitions with their checks and
catalogue entries, and no frozen statement. The second (this one) freezes the information function,
the index and the escape lemma: `prop:dual`, `prop:kinfty`, `prop:regularity`, `cor:largegap`,
`lem:index`, `lem:escape` (20 statements). The next ones freeze the rest, in this order (see Open
problems for the reason of the order):

1. the concentration and the appendix lemmas on $\mathcal K$: `thm:deviation`, `cor:confseq`,
   `lem:G`, `lem:repr`, `lem:strict`, `lem:lsc`, `lem:lambda`, `lem:weak`, `lem:finite`,
   `lem:alllaws`, `lem:mixkl`, `lem:atom`, `lem:mixture`, `lem:expansion`, `lem:tail`,
   `lem:mixbound` (split again if they do not fit in one pull request);
2. the regret: `thm:main`, `cor:exact`, `lem:decomp`, `lem:termA`, `lem:termB`, `lem:termC`.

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
| prop:dual | frozen | Incognita.Statements.P005.kinf_eq_normalised | (i), the formulas: $\mathcal K=\mathcal K^{\ge}$ and the two infima over $(c,s)$ |
| prop:dual | frozen | Incognita.Statements.P005.kinf_mono_rightContinuous | (i), non-decreasing and right-continuous in $\mu$ |
| prop:dual | frozen | Incognita.Statements.P005.normalised_class | (ii) |
| prop:dual | frozen | Incognita.Statements.P005.dual_set | (iii) |
| prop:dual | frozen | Incognita.Statements.P005.normalisedKinf_dual | (iv), both cases |
| prop:dual | frozen | Incognita.Statements.P005.kinf_dual | (v), (`eq:dual`) |
| prop:dual | frozen | Incognita.Statements.P005.normalisedKinf_finite_support | (vi) |
| prop:kinfty | frozen | Incognita.Statements.P005.largest_atom | (i) |
| prop:kinfty | frozen | Incognita.Statements.P005.kinf_le_kinfInfty | (ii) |
| prop:kinfty | frozen | Incognita.Statements.P005.kinf_dirac | (iii) |
| prop:kinfty | frozen | Incognita.Statements.P005.kinfInfty_bounds | (iv) |
| prop:regularity | frozen | Incognita.Statements.P005.kinf_lowerSemicontinuous | (i) |
| prop:regularity | frozen | Incognita.Statements.P005.kinf_continuous_level | (ii) |
| prop:regularity | frozen | Incognita.Statements.P005.kinf_pos | (iii) |
| cor:largegap | frozen | Incognita.Statements.P005.kinf_large_gap |  |
| lem:index | frozen | Incognita.Statements.P005.kinf_empirical_usc | (i), the empirical $\mathcal K$ is upper semicontinuous, hence Borel |
| lem:index | frozen | Incognita.Statements.P005.klucbKurt_wellDefined | (i), the index is Borel in the history, and some learner has `IsKLUCBKurt κ alg` (the paper's "a well-defined algorithm") |
| lem:index | frozen | Incognita.Statements.P005.klucbKurtIndex_eq_top | (ii) |
| lem:index | frozen | Incognita.Statements.P005.klucbKurtIndex_const_rewards | (iii) |
| thm:main | frozen | (fourth statements pull request) | items (i)–(ii) |
| cor:exact | frozen | (fourth statements pull request) | items (i)–(iv) |
| thm:deviation | frozen | (third statements pull request) | items (i)–(ii) |
| cor:confseq | frozen | (third statements pull request) | |
| lem:escape | frozen | Incognita.Statements.P005.escape |  |
| cite:L17-thm2 | cited | (not frozen) | compared with, not used |
| cite:L17-thm9 | cited | (not frozen) | compared with, not used |
| cite:AJK21-cor2 | cited | (not frozen) | compared with, not used |
| cite:PA26-thm3.1 | cited | (not frozen) | compared with, not used |
| lem:G | frozen | (third statements pull request) | items (a)–(d) |
| lem:repr | frozen | (third statements pull request) | |
| lem:strict | frozen | (third statements pull request) | items (a)–(b) |
| lem:lsc | frozen | (third statements pull request) | |
| lem:lambda | frozen | (third statements pull request) | items (a)–(d) |
| lem:weak | frozen | (third statements pull request) | |
| lem:finite | frozen | (third statements pull request) | |
| lem:alllaws | frozen | (third statements pull request) | |
| lem:mixkl | frozen | (third statements pull request) | |
| lem:atom | frozen | (third statements pull request) | |
| lem:mixture | frozen | (third statements pull request) | |
| lem:expansion | frozen | (third statements pull request) | |
| lem:tail | frozen | (third statements pull request) | |
| lem:decomp | frozen | (fourth statements pull request) | |
| lem:termA | frozen | (fourth statements pull request) | |
| lem:termB | frozen | (fourth statements pull request) | |
| lem:termC | frozen | (fourth statements pull request) | |
| lem:mixbound | frozen | (third statements pull request) | |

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
    `prop:regularity`(i), `lem:escape`, and later `lem:lsc`) use Mathlib's `ProbabilityMeasure ℝ`
    with its topology of weak convergence, which is the paper's (convergence of $\int f\,dP$ for
    bounded continuous $f$); a sequence is indexed by `ℕ`, and its convergence is `Tendsto … atTop`.
    The statements about a single law use `P : Measure ℝ` with `[IsProbabilityMeasure P]`.
11. **Items split into several statements.** An item whose claims are of different kinds is
    frozen as several statements, each citing the item and its part: `prop:dual`(i) (the formulas;
    the monotonicity and right-continuity in $\mu$) and `lem:index`(i) (the empirical $\mathcal K$ on
    $\mathbb R^n$; the index and the existence of the learner). Every other item is one statement,
    its claims joined by `∧`.
12. **Small forms.** "Not a Dirac mass" is `∀ x, P ≠ Measure.dirac x`; "finitely supported" is
    `∃ S : Finset ℝ, R (↑S)ᶜ = 0`, and the support of such a law is the set of its atoms (its
    complement is `{y | R {y} = 0}`); "a subsequence" is a strictly increasing `φ : ℕ → ℕ`; a
    `liminf` of values of $\mathcal K$ or $\mathcal K_{\mathcal G}$ is `Filter.liminf` in the complete
    lattice `ℝ≥0∞`, where it is never a junk value; $\kappa^{-1/2}$ is `(√κ)⁻¹`; the asymptotic
    expansion of `prop:kinfty`(iv) is `Asymptotics.IsBigO` along `atTop`; the maximum of the dual
    objective is `IsGreatest` of the image of $\Lambda$; a supremum over $\mathrm{int}\,\Lambda$ is
    `⨆ lam ∈ interior (kurtDualSet κ), …` in `EReal`.
13. **For the next statements pull request (`thm:deviation`, `cor:confseq`).** As P004's
    `kinf_time_uniform` and `kinf_lower_deviation`: the sample is `X : ℕ → Ω → ℝ` with
    `∀ i, HasLaw (X i) P ℙ` and `iIndepFun X ℙ`, $\hat P_n$ is
    `(n : ℝ≥0∞)⁻¹ • ∑ l ∈ Finset.range n, Measure.dirac (X l ω)`, and `n 𝒦` is the product in
    `ℝ≥0∞`, compared with `ENNReal.ofReal` of the real level. In `thm:deviation`(ii) the constants
    $\delta,J,\eta$ "depend only on $P,\mu,\varepsilon,\kappa$": they are chosen before the probability
    space (`∃ δ J η, ∀ (Ω : Type u) …`, with an explicit universe `u`), and the event
    $\mathcal K(\hat P_n,\mu-\delta)\le\mathcal K(P,\mu)-\varepsilon$ is
    `dInf … (μ - δ) + ENNReal.ofReal ε ≤ dInf … P μ` (decision 2). In `cor:confseq` the suprema
    $U^\pm_n$ are `sSup` in `EReal` of the images of the sets of reals, as `klucbKurtIndex`.

## Back-translations

Each frozen statement read from the Lean alone, then its differences with the paper's node. Every
statement assumes `1 < κ`; "a law" is a probability measure on `ℝ`, $\mathcal K(P,\mu)$ is
`dInf (kurtosisLaws κ) P μ` in $[0,\infty]$, $\mathcal K_{\mathcal G}$ is `normalisedKinf κ`, and
$\tau_{c,s}P$ is the image of $P$ by $x\mapsto(x-c)/s$.

**`kinf_eq_normalised`** (`prop:dual`(i), formulas). For every law $P$ and real $\mu$:
$\mathcal K(P,\mu)$ equals the infimum of $\mathrm{KL}(P,Q)$ over the laws $Q$ of `kurtosisLaws κ`
with $\int x\,dQ\ge\mu$, equals $\inf_{c>\mu}\inf_{s>0}\mathcal K_{\mathcal G}(\tau_{c,s}P)$, and equals
the same with $c\ge\mu$. Differences: none in content.

**`kinf_mono_rightContinuous`** (`prop:dual`(i), in the level). For every law $P$, the map
$\mu\mapsto\mathcal K(P,\mu)\in[0,\infty]$ is monotone, and continuous within $[\mu,\infty)$ at every
$\mu$. Differences: none.

**`normalised_class`** (`prop:dual`(ii)). Every mixture $tQ_1+(1-t)Q_2$, $t\in[0,1]$, of two laws of
$\mathcal G$ is in $\mathcal G$; the set of probability measures whose measure is in $\mathcal G$ is
compact for the weak topology; $\mathcal G\subseteq$ `kurtosisLaws κ`; $R\mapsto\mathcal K_{\mathcal G}(R)$
is lower semicontinuous on `ProbabilityMeasure ℝ`; and for every law $R$ with
$\mathcal K_{\mathcal G}(R)<\infty$ some $Q\in\mathcal G$ has $\mathrm{KL}(R,Q)=\mathcal K_{\mathcal G}(R)$.
Differences: none in content (convexity written out).

**`dual_set`** (`prop:dual`(iii)). `kurtDualSet κ` $\subseteq\mathbb R\times\mathbb R$ is compact, convex,
contained in $[-1/\sqrt\kappa,1/\sqrt\kappa]\times[0,1/(\kappa(\kappa-1))]$, has a non-empty interior, and
equals $\{\lambda:0\le\lambda_2\le1/(\kappa(\kappa-1)),\ |\lambda_1|\le$ `kurtDualHalfWidth κ λ₂`$\}$.
Differences: none.

**`normalisedKinf_dual`** (`prop:dual`(iv)). For every law $R$: if
$\int^-\log(1+|y|)\,dR=\infty$, then $\mathcal K_{\mathcal G}(R)=\infty$ and the supremum over the
interior of $\Lambda$ of `kurtDualObjective κ R λ` is $+\infty$; if it is finite, then for every
$\lambda\in\Lambda$ the lower integral of $(\log h_\lambda)^+$ is finite, $\mathcal K_{\mathcal G}(R)$ (in
`EReal`) is the greatest value of the objective on $\Lambda$ and its supremum on the interior, and
$\mathcal K_{\mathcal G}(R)<\infty$. Differences: "well defined with values in $[-\infty,\infty)$" is read as
the integrability of the positive part, the convention of `kurtDualObjective` (decision 5).

**`kinf_dual`** (`prop:dual`(v)). For every law $P$ and real $\mu$, $\mathcal K(P,\mu)$ (in `EReal`) is
$\inf_{c>\mu}\inf_{s>0}\sup_{\lambda\in\mathrm{int}\,\Lambda}$ of `kurtDualObjective κ (τ_{c,s} P) λ`.
Differences: the paper's $\mathbb E_P\log h_\lambda((X-c)/s)$ is written as the objective of the image law
$\tau_{c,s}P$ (a change of variables).

**`normalisedKinf_finite_support`** (`prop:dual`(vi)). For every law $R$ carried by a finite set, some
$Q\in\mathcal G$ has $\mathrm{KL}(R,Q)=\mathcal K_{\mathcal G}(R)$, and a set $A$ of at most two points
carries all the mass that $Q$ gives to the non-atoms of $R$. Differences: "at most two atoms outside
the support of $R$" is read as in `lem:finite`: outside the support of $R$, $Q$ is carried by at most
two points.

**`largest_atom`** (`prop:kinfty`(i)). Every $Q\in$ `kurtosisLaws κ` has $Q\{y\}\le q_\kappa$ for every
$y$; for $y'\ne y$, the law $q_\kappa\delta_y+(1-q_\kappa)\delta_{y'}$ is in `kurtosisLaws κ`, gives the
mass $q_\kappa$ to $y$, and has kurtosis $\kappa$. Differences: none (masses in `ℝ≥0∞`).

**`kinf_le_kinfInfty`** (`prop:kinfty`(ii)). For every law $P$ with $x^4$ integrable and every $\mu$,
$\mathcal K(P,\mu)\le\mathcal K_\infty(\kappa)$. Differences: none.

**`kinf_dirac`** (`prop:kinfty`(iii)). For all reals $y,\mu$, $\mathcal K(\delta_y,\mu)=\mathcal K_\infty(\kappa)$.
Differences: none.

**`kinfInfty_bounds`** (`prop:kinfty`(iv)). For every $\kappa>1$,
$\kappa<1/\mathcal K_\infty(\kappa)<\kappa+2$, and $1/\mathcal K_\infty(\kappa)-\kappa-3/2=O(1/\kappa)$ as
$\kappa\to\infty$. Differences: none.

**`kinf_lowerSemicontinuous`** (`prop:regularity`(i)). For a probability measure $P$ with $x^4$
integrable and not a Dirac mass, a real $\mu$, a sequence $P_n\to P$ in `ProbabilityMeasure ℝ` and reals
$\mu_n\to\mu$: $\mathcal K(P,\mu)\le\liminf_n\mathcal K(P_n,\mu_n)$. Differences: none.

**`kinf_continuous_level`** (`prop:regularity`(ii)). For such a law $P$, $\mu'\mapsto\mathcal K(P,\mu')$
is continuous from $\mathbb R$ to $[0,\infty]$ and tends to $\mathcal K_\infty(\kappa)$ as
$\mu'\to\infty$. Differences: the unused standing $\mu$ of the proposition is omitted.

**`kinf_pos`** (`prop:regularity`(iii)). For such a law $P$ and $\mu>\int x\,dP$,
$\mathcal K(P,\mu)>0$. Differences: none.

**`kinf_large_gap`** (`cor:largegap`). For $P\in$ `kurtosisLaws κ` with $m=\int x\,dP$ and
$\sigma=\sqrt{\mathrm{Var}P}$: $\mathcal K(P,m+\Delta)=\mathcal K(\tau_{m,\sigma}P,\Delta/\sigma)$ for every
$\Delta$, and $\Delta\mapsto\mathcal K(P,m+\Delta)$ is continuous, monotone, $0$ for $\Delta\le0$, positive
for $\Delta>0$, and tends to $\mathcal K_\infty(\kappa)$. Differences: none.

**`kinf_empirical_usc`** (`lem:index`(i), first claim). For $n\ge1$ and real $\mu$, the map
$x\in\mathbb R^n\mapsto\mathcal K(\frac1n\sum_i\delta_{x_i},\mu)$ is upper semicontinuous and measurable.
Differences: none.

**`klucbKurt_wellDefined`** (`lem:index`(i), second claim). For a finite type of arms with at least two
elements, measurable singletons: for every $n$ and arm $a$, `klucbKurtIndex κ n h a` is a measurable
function of the history $h$; and some LML learner satisfies `IsKLUCBKurt κ`. Differences: "the index is
a Borel function of the rewards observed up to round $t$" is measurability in the whole history (the
arms pulled and the rewards); "a well-defined algorithm" is the existence of a learner (decision 7).

**`klucbKurtIndex_eq_top`** (`lem:index`(ii)). For every history $h$ of $n$ rounds and arm $a$ pulled at
least once in it, with $N_a\mathcal K_\infty(\kappa)\le g(n,N_a)$: the index is $+\infty$. Differences: the
hypothesis $N_a\ge1$ is the lemma's $n\ge1$ (the paper's index is defined at the rounds $t\ge K$).

**`klucbKurtIndex_const_rewards`** (`lem:index`(iii)). Same history and arm, all the rewards of $a$ in
$h$ equal: the index is $+\infty$ when $N_a\mathcal K_\infty(\kappa)\le g(n,N_a)$, and $-\infty$ when
$g(n,N_a)<N_a\mathcal K_\infty(\kappa)$. Differences: as for (ii).

**`escape`** (`lem:escape`). For $P$ in `ProbabilityMeasure ℝ` not a Dirac mass, $P_n\to P$, reals $c_n$
bounded below and $s_n>0$: there is a strictly increasing $\varphi$ such that either
$(c_{\varphi n},s_{\varphi n})\to(c_0,s_0)$ with $s_0>0$ and
$\mathcal K_{\mathcal G}(\tau_{c_0,s_0}P)\le\liminf_n\mathcal K_{\mathcal G}(\tau_{c_{\varphi n},s_{\varphi n}}P_{\varphi n})$,
or $\mathcal K_\infty(\kappa)\le$ that $\liminf$. Differences: none.

## Open problems

- None of the nodes frozen so far seems false or ill-posed.
- **Non-vacuity of the statements about KL-UCB-Kurt.** The hypotheses of `thm:main`, `cor:exact`(ii),
  `lem:decomp` and `lem:termA`–`lem:termC` include a learner with `IsKLUCBKurt κ alg` and at least two
  arms. Such a learner needs a measurable index (an LML policy is a measurable kernel), which is the
  paper's `lem:index`(i), now frozen as `klucbKurt_wellDefined` (whose conclusion includes the
  existence of such a learner). The library has no such learner yet (with one arm, the constant
  learner is one: `isKLUCBKurt_const_of_subsingleton`). Hence the order above: the statements about
  the learner come last, so that `prove` can prove `klucbKurt_wellDefined` first and their witnesses
  are unconditional; otherwise they take the existence of the learner as a hypothesis, as P004's
  `ufc_lower_bound_satisfiable`. The same holds for `cor:exact`(i), whose hypothesis is a learner
  consistent over $\mathcal H_\kappa^\alpha$.
