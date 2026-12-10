# Blueprint of P004-imed-finite-variance

Lean names of the paper's nodes. Statuses are computed by the audit, not stored here.

The formalisation is split (AGENTS.md §6.1; role `formalize-statements`, Size): the first statements
pull request adds the definitions with their checks and catalogue entries, and no frozen statement;
the next ones freeze every result of the paper, in the order of the table below. The second one
freezes the four main results (`thm:main`, `cor:optimal`, `thm:counter`, `cor:pareto`); the lemmas
and the proposition of the appendices come next.

| Label | Kind | Lean name | Notes |
|---|---|---|---|
| def:model | definition | Incognita.StochasticBandits.semiBoundedLaws, Incognita.StochasticBandits.semiBoundedMomentLaws | new (`Incognita/StochasticBandits/SemiBounded.lean`); $\mathcal M_r$ = `semiBoundedMomentLaws r \ {Measure.dirac 1}`; arms, instances, means, $m^\star$, $\Delta_a$ reused (LML: `Kernel α ℝ`, `(ν a)[id]`, `gap ν a`) |
| def:kinf | definition | LMLExplore.Bandits.dInf, InformationTheory.klDiv | reused: $\mathcal K_{\inf}(P,\mu;\mathcal D)$ = `dInf D P μ` (strict inequality, `inf ∅ = ∞`), $\mathcal K_{\inf}(P,\mu)$ = `dInf semiBoundedLaws P μ`; the empirical law $\hat P[x_{1:s}]$ is written `(s : ℝ≥0∞)⁻¹ • ∑ l ∈ Finset.range s, Measure.dirac (x l)`, as in P000 |
| def:run | definition | Learning.Algorithm, Learning.trajMeasure, Learning.Environment.bandit, Learning.pullCount, Bandits.regret | reused (LML), as in P007; the samples $X_{a,s}$ are LML's `rewardByCount A R a s` (the array model, law `⨂ (a, m), ν a`: `hasLaw_rewardByCount_infinitePi`) |
| def:classes | definition | LMLExplore.Bandits.IsConsistent, Incognita.StochasticBandits.IsUniformlyFastConvergent | reused (LMLExplore; P007) |
| def:imed | definition | Incognita.StochasticBandits.IsIMED, Incognita.StochasticBandits.imedIndex, Incognita.StochasticBandits.imedDiv, Incognita.StochasticBandits.imedKinf, Incognita.StochasticBandits.imedBestMean, Incognita.StochasticBandits.imedProd, Incognita.StochasticBandits.imed | new (`Incognita/StochasticBandits/IMED.lean`); "IMED with any tie rule" is `IsIMED alg`; `imed` is one instance (planned roadmap name) |
| def:rate | definition | Incognita.StochasticBandits.dualObjective, Incognita.StochasticBandits.dualMaximiser, Incognita.StochasticBandits.chernoffRate | new; $\mathcal K_i$ and $\tilde\Lambda_i(\delta)$ written inline in the statements |
| def:dev | definition | Incognita.StochasticBandits.devWeight, Incognita.StochasticBandits.devFunctional | new |
| thm:main | frozen | Incognita.Statements.P004.main_constants | the constants: $0<\mathcal K_i<\infty$, and $\tilde\Lambda_i(\delta)>0$, $\Gamma(\nu_j,m^\star-\delta)<\infty$ for every admissible $\delta$; proof: Incognita.P004.main_constants |
| thm:main | frozen | Incognita.Statements.P004.imed_pullCount_le | the finite-time bound; proof: Incognita.P004.imed_pullCount_le |
| cite:HT15-thm3 | cited | (not frozen) | compared with, not used |
| cite:GMS19-thm1 | cited | (not frozen) | used by cor:optimal and cor:pareto; LMLExplore has the consistent form (`eventually_mul_log_le_integral_pullCount_of_isConsistent`); the uniformly fast convergent form: Incognita.StochasticBandits.eventually_mul_log_le_integral_pullCount_of_isUniformlyFastConvergent (and `…_regret_…` for the regret), from LMLExplore's bound through the alternatives, with Incognita.StochasticBandits.IsUniformlyFastConvergent.eventually_integral_sub_pullCount_le_rpow in place of consistency |
| cor:optimal | frozen | Incognita.Statements.P004.imed_limsup | (a); proof: Incognita.P004.imed_limsup |
| cor:optimal | frozen | Incognita.Statements.P004.best_mean_lt_one | (b), every instance of $\mathcal M_r^\alpha$ has $m^\star<1$; proof: Incognita.P004.best_mean_lt_one (from Incognita.P004.integral_id_lt_one_of_ne_dirac; $r\ge2$ unused) |
| cor:optimal | frozen | Incognita.Statements.P004.imed_isConsistent | (b), consistent and uniformly fast convergent on $\mathcal M_r$ |
| cor:optimal | frozen | Incognita.Statements.P004.imed_tendsto_pullCount | (b), the limit of $\mathbb E N_i(T)/\log T$ and $\mathcal K_{\inf}(\nu_i,m^\star)=\mathcal K_{\inf}(\nu_i,m^\star;\mathcal M_r)$ |
| cor:optimal | frozen | Incognita.Statements.P004.imed_tendsto_regret | (b), the limit of $R_T/\log T$ |
| cor:optimal | frozen | Incognita.Statements.P004.ufc_lower_bound | (b), the lower bounds for the learners uniformly fast convergent on $\mathcal M_r$ (Theorem `cite:GMS19-thm1` on $\mathcal M_r$, and the regret form); witness conditional, see Open problems; proof: Incognita.P004.ufc_lower_bound |
| thm:counter | frozen | Incognita.Statements.P004.counter_power | (i) |
| thm:counter | frozen | Incognita.Statements.P004.counter_square | (ii), with the value of $\mathcal K_{\inf}(\delta_0,m(P))$ |
| cor:pareto | frozen | Incognita.Statements.P004.pareto_law | the law $P_{q,\varpi}$ (`Incognita.StochasticBandits.paretoLowerLaw q ϖ`): in $\mathcal S$, its mean, its moments; proof: Incognita.P004.pareto_law (moments: Incognita.P004.integrable_abs_rpow_paretoLowerLaw_iff) |
| cor:pareto | frozen | Incognita.Statements.P004.pareto_regret_power | (a), the regret bound |
| cor:pareto | frozen | Incognita.Statements.P004.imed_not_isConsistent | (a), not consistent on $\mathcal S_{1+p}$ |
| cor:pareto | frozen | Incognita.Statements.P004.pareto_square | (b) |
| cor:pareto | frozen | Incognita.Statements.P004.pareto_example_class | (b), the example $\mathcal C=\bigcap_{r<2}\mathcal S_r$; proof: Incognita.P004.pareto_example_class |
| lem:three-moments | frozen | (next statements pull request) | |
| lem:sup | frozen | (next statements pull request) | items (a) and (b) |
| prop:key | frozen | (next statements pull request) | |
| cite:HT15-thm2 | cited | (not frozen) | its empirical form is lem:dualfacts(c) |
| lem:dualfacts | frozen | (next statements pull request) | items (a)–(d); (c) also identifies `imedKinf` with the primal $\mathcal K_{\inf}$ of the empirical law; (d) is already the library check `Incognita.StochasticBandits.dInf_semiBoundedLaws_dirac_zero` (its proof will be one line) |
| lem:optimizer | frozen | (next statements pull request) | items (a)–(c) |
| lem:shift | frozen | (next statements pull request) | |
| lem:subopt | frozen | (next statements pull request) | |
| lem:class | frozen | (next statements pull request) | proved before freezing: Incognita.P004.dInf_moment_eq (for $r\ge0$ and every $\mu$), through the competitor Incognita.P004.exists_mem_klDiv_le (the density $dQ/dP$ capped at $1$ below $-t$, the lost mass moved to $1$; no dual formula) |
| lem:pa-assumptions | frozen | (next statements pull request) | items (a)–(c) |
| lem:decomp | frozen | (next statements pull request) | |
| lem:termA | frozen | (next statements pull request) | |
| lem:termB | frozen | (next statements pull request) | |
| lem:termC | frozen | (next statements pull request) | |
| lem:bennett | frozen | (next statements pull request) | |
| lem:grid | frozen | (next statements pull request) | |
| lem:moments | frozen | (next statements pull request) | items (a) and (b) |
| lem:goodpart | frozen | (next statements pull request) | |
| lem:jump | frozen | (next statements pull request) | |
| lem:explore | frozen | (next statements pull request) | |
| lem:pairs | frozen | (next statements pull request) | |

## Modelling decisions

1. **Laws and the model.** A law is a `Measure ℝ`. $\mathcal S$ is `semiBoundedLaws`: probability
   measures with `∀ᵐ x ∂P, x ≤ 1` (that is $P((-\infty,1])=1$) and `Integrable id P`. $\mathcal S_r$
   is `semiBoundedMomentLaws r`, with the moment condition `Integrable (fun x ↦ |x| ^ r) P`, which for
   this continuous function is the finiteness of $\mathbb E_P|X|^r$. $\mathcal M_r$ is not a new
   definition: `semiBoundedMomentLaws r \ {Measure.dirac 1}`. The roadmap's planned `momentLaws ε B`
   is another class ($\mathbb E_P|X|^{1+\varepsilon}\le B$, no upper bound on the rewards) and is not
   used here. Means are Bochner integrals `P[id]`, as in LMLExplore's `dInf` and LML's `gap`.
2. **$\mathcal K_{\inf}$** is LMLExplore's `dInf semiBoundedLaws P μ` (strict inequality on the mean,
   `inf ∅ = ∞`, in `ℝ≥0∞`); no new definition. On a class $\mathcal D$, `dInf D P μ`.
3. **Instances and learners**, as in P007: arms a `Fintype α` with `[Nontrivial α]` for $K\ge2$,
   `[MeasurableSpace α] [MeasurableSingletonClass α]`; an instance is `ν : Kernel α ℝ` with
   `[IsMarkovKernel ν]` and `∀ a, ν a ∈ semiBoundedLaws` ($\nu\in\mathcal S^\alpha$); a learner is an
   LML `Algorithm Unit α ℝ`, run by `trajMeasure alg (Environment.bandit ν)`; rounds from `0`, as in
   the paper; $N_a(T)$ is `pullCount IT.action a T`. The paper's uniform seed $U$ is the
   randomisation of LML's policies.
4. **IMED and its tie rules.** The paper's "IMED with any tie rule" is "every `alg` with
   `IsIMED alg`": after every history, the policy gives mass `1` to the arms of minimal
   `imedIndex`. The index is in `EReal`: `⊥` for an arm not yet pulled, so that IMED pulls every
   arm once before any arm twice, in an order chosen by the tie rule (the first $K$ rounds of
   Algorithm 1), and otherwise $N_a D_a + \log N_a\in[0,\infty]$, with $N\cdot\infty=\infty$ for
   $N\ge1$. $\hat m_a(t)$ is LML's `empMean'`, $\hat m^\star(t)$ is `imedBestMean` (the maximum over
   the arms), and $D_a(t)$ (`imedDiv`) is `0` for an empirical leader ($\hat m_a=\hat m^\star$,
   exact equality, as in the paper). `imed` (LMLExplore's index policy on `-imedIndex`) is one IMED
   learner (`isIMED_imed`).
5. **The empirical divergence of the index** (`imedKinf`) is written with the empirical dual
   formula of Lemma `lem:dualfacts`(c), not with `dInf` of the empirical law: `+∞` if
   $\mu\ge1$ (Lemma `lem:dualfacts`(b)), and for $\mu<1$ the supremum over the rational
   $\lambda\in[0,1/(1-\mu)]$ of `ENNReal.ofReal (log (∏ (1 - λ (x - μ))) / N_a)`, the product over
   the rewards of the arm in the history. Reason: a learner is a sequence of measurable maps
   (Definition `def:run`; the tie rule is measurable, Definition `def:imed`), and the non-vacuity of
   every frozen statement about IMED needs an IMED learner in Lean, hence a measurable index; the
   rational supremum makes the index measurable by construction (as P000's `HY.pseudoKinf`). For
   rewards at most `1` the product is a nonnegative polynomial in $\lambda$, so the rational
   supremum is its maximum on $[0,1/(1-\mu)]$, and truncating the logarithm at `0` changes nothing
   since the value at $\lambda=0$ is $0$; Lemma `lem:dualfacts`(c), to be frozen in the primal form,
   is exactly the identity `imedKinf = dInf semiBoundedLaws (empirical law) μ` on such histories, so
   the frozen statements about IMED are those of the paper once it is proved. The paper's own
   measurability argument (Lemma `lem:dualfacts`(c), "its maximum over $[0,1/(1-\mu)]$ equals its
   supremum over the countable set of rational $\lambda$") is the same construction.
   It is the formula of P000's `HY.pseudoKinf` with the weight `w₀ = 0` and the cutoff `n`:
   `imedKinf_eq_pseudoKinf` proves `imedKinf n h a μ = HY.pseudoKinf 0 h n a μ` for $\mu<1$ and
   rewards of `a` at most `1` (the closed endpoint $\lambda(1-\mu)=1$ adds nothing to the strict
   range of `pseudoKinf`). It is kept as its own definition because `pseudoKinf` is read at batch
   ends, with a weight `w₀` and a cutoff, which the paper's IMED does not have; the lemma ties the
   two. On a history where the arm has a reward above `1` the value is junk (the primal
   $\mathcal K_{\inf}$ would be $+\infty$, since $\hat\nu_a\not\ll Q$ for every $Q\in\mathcal S$);
   such histories are null under every bandit with arms in $\mathcal S$, so `IsIMED` is unaffected
   on the runs the paper considers.
6. **The dual function and $\lambda^\star$.** $L(\lambda)=\mathbb E_P\log(1-\lambda(X-\mu))$ takes
   values in $[-\infty,\infty)$ (Lemma `lem:optimizer`(a)); `dualObjective` writes it in `EReal` as
   the lower integral of the positive part of the logarithm minus that of its negative part, the
   negative part being `∞` where $1-\lambda(x-\mu)\le0$ (the paper's $\log0=-\infty$). A Bochner
   integral would give the junk value `0` when the negative part is not integrable, and
   `Real.log 0 = 0`. `dualMaximiser P μ` is a maximiser of `dualObjective P μ` on
   $[0,1/(1-\mu)]$ chosen by `Classical.choose` (the paper's "fixed once and for all"), and `0` if
   none exists (never under the hypotheses $P\in\mathcal S$, $m(P)<\mu<1$ of Definition
   `def:rate`, by Lemma `lem:optimizer`(a)).
7. **The rate** `chernoffRate P μ u` is the real supremum over the subtype `Set.Icc (-1) 0` of
   `η * u - log ∫ (1 - λ⋆ (x - μ)) ^ η ∂P` (not `⨆ η ∈ Set.Icc …`, whose empty inner suprema would be
   `0` in `ℝ`). `Real.rpow` gives `0 ^ η = 0` for `η < 0` where the paper has `+∞`; this happens
   only on a `P`-null set at a maximiser (Lemma `lem:optimizer`(b)), where the integrand has
   expectation at most `1`, and the supremum is bounded above by Jensen's inequality and Lemma
   `lem:optimizer`(c); these are the paper's hypotheses whenever $\tilde\Lambda$ is used. The paper's
   $\mathcal K_i=\mathcal K_{\inf}(\nu_i,m^\star)$ and
   $\tilde\Lambda_i(\delta)=\tilde\Lambda(\nu_i,m^\star,\mathcal K_i-\delta/(1-m^\star))$ will be
   written inline (with `(dInf semiBoundedLaws (ν i) m⋆).toReal`, finite by `thm:main`).
8. **The deviation functional.** `devWeight μ s x` is $w_s(x;\mu)$ for a sequence `x : ℕ → ℝ`
   indexed from `0` (the paper's $x_1,\dots,x_s$ are `x 0, …, x (s-1)`), in `ℝ≥0∞`, with
   $\exp(+\infty)=+\infty$ and $0\cdot\infty=0$ through the indicator of $\bar x_s\le\mu$.
   `devFunctional P μ` is $\Gamma(P,\mu)$: the lower integral `∫⁻` of `⨆ s, devWeight μ (s + 1) x`
   against Mathlib's `Measure.infinitePi fun _ : ℕ ↦ P` (the law of an i.i.d. sequence). The lower
   integral is the integral because $w_s$ is Borel (Lemma `lem:dualfacts`(c)). On a run, the
   sequence $X_{j,\cdot}$ of Lemma `lem:sup`(b) is `fun m ↦ rewardByCount A R j (m + 1) ω`, whose law
   is that product measure (LML's `hasLaw_rewardByCount_infinitePi`).
9. **Pareto lower tails.** $P_{q,\varpi}$ is `paretoLowerLaw q ϖ`:
   `ofReal (1 - ϖ) • δ_1 + ofReal ϖ • (paretoMeasure 1 q).map (fun v ↦ -v)`, the law of `V` being
   Mathlib's `ProbabilityTheory.paretoMeasure 1 q` (density $q v^{-q-1}$ on $[1,\infty)$, that is
   $P(V\ge v)=v^{-q}$).
10. **Planned forms of the statements** (next pull request): `liminf`/`limsup` of
    $\mathbb E N_i(T)/\log T$ in eventual form (`∀ c < L, ∀ᶠ T in atTop, …` and
    `∀ c > L, ∀ᶠ T in atTop, …`, the roadmap's convention); the bounds of `thm:main` in `ℝ`, with
    `Γ` through `ENNReal.toReal` after its finiteness; the "on every run" statements (`lem:sup`,
    `lem:decomp`, `lem:termA`, `lem:termB`) almost surely under `trajMeasure`, or on LML's array
    model with `rewardByCount`.
11. **Forms of the frozen main results** (second statements pull request). One statement per
    claim, grouped when the claims share their hypotheses: `thm:main` has two statements (the
    constants, and the finite-time bound), `cor:optimal` six, `thm:counter` two, `cor:pareto` four.
    The arms are `[Finite α]` when no sum over the arms appears (the linter
    `unusedFintypeInType`), `[Fintype α]` for the regret limits; `[Nontrivial α]` is the paper's
    $K\ge2$. An instance is `ν : Kernel α ℝ` with `[IsMarkovKernel ν]` (needed to form the run;
    it follows from the membership hypotheses) and `ν ∈ productClass (fun _ ↦ 𝒟)` for
    $\nu\in\mathcal D^\alpha$ (P007's `productClass`). $m^\star$ is `⨆ a, ∫ x, id x ∂(ν a)`, the
    term of LML's `gap`. The paper's two-arm instances (`thm:counter`, `cor:pareto`) are a type
    with two distinct arms `a₁ ≠ a₂` and no other, `a₁` the paper's arm $1$.
    $\mathcal K_i$ and $\Gamma$ enter the real expressions through `ENNReal.toReal`: each such
    statement concerns a case where the value is finite (`main_constants`, `best_mean_lt_one`),
    and for a lower bound a junk value would only weaken the claim. The `liminf`/`limsup` are in
    eventual form; the limits are Mathlib's `Tendsto` of a real sequence.
12. **Uniformity in the tie rule.** `thm:counter`(i) says that $T_0$ depends on $P$; its proof
    gives a $T_0$ depending on $\kappa$, $q$, $y_0$ and the tail of $P$ only. `counter_power`
    therefore puts `∃ T₀` before the learner. The other "for every large $T$" claims
    (`cor:pareto`(a)) and the `liminf`/`limsup` are stated for each learner, which is what the
    corollaries say.

## Back-translations

Each frozen statement read from the Lean alone, then its differences with the paper's node.

**`main_constants`** (`thm:main`). For a finite type of at least two arms, a Markov kernel `ν` all
of whose laws are probability measures on $(-\infty,1]$ with a finite mean, with
$\sup_a\int x\,d\nu_a<1$, an arm `j` of gap $0$ whose law also has $\int|x|^2<\infty$, and an
arm `i` of positive gap: $0<\mathcal K_{\inf}(\nu_i,m^\star;\mathcal S)<\infty$, and for every
real $\delta$ with $0<\delta<(1-m^\star)\mathcal K/2$ (with $\mathcal K$ that divergence), the
rate `chernoffRate (ν i) m⋆ (𝒦 - δ/(1 - m⋆))` is positive and the deviation functional
`devFunctional (ν j) (m⋆ - δ)` is finite. Differences: none in content; $\delta$ is quantified in
the conclusion instead of being fixed in the text.

**`imed_pullCount_le`** (`thm:main`). Same instance, arms `i`, `j`, and $\delta$ in the same
range; for every learner whose policy, after every history, puts mass $1$ on the arms of minimal
IMED index, and every $T\ge1$: $\mathbb E N_i(T)\le1+\log T/(\mathcal K-2\delta/(1-m^\star))
+1/(1-e^{-\tilde\Lambda})+\Gamma(\nu_j,m^\star-\delta)$, with $\mathcal K$ and $\Gamma$ through
`toReal` (both finite by `main_constants`). Differences: none in content.

**`imed_limsup`** (`cor:optimal`(a)). Same instance and arms, any IMED learner, and any real
$c>1/\mathcal K$: eventually $\mathbb E N_i(T)\le c\log T$. Differences: the `limsup` in eventual
form; the hypotheses are those of `thm:main` without $\delta$, as in the paper.

**`best_mean_lt_one`** (`cor:optimal`(b)). For $r\ge2$ and a kernel all of whose laws lie in
`semiBoundedMomentLaws r` and differ from $\delta_1$: $\sup_a\int x\,d\nu_a<1$. Differences: none.

**`imed_isConsistent`** (`cor:optimal`(b)). For $r\ge2$, every IMED learner is consistent
(LMLExplore's `IsConsistent`) and uniformly fast convergent (`IsUniformlyFastConvergent`) on the
class of kernels with laws in $\mathcal S_r\setminus\{\delta_1\}$. Differences: none.

**`imed_tendsto_pullCount`** (`cor:optimal`(b)). For $r\ge2$, a Markov kernel with laws in
$\mathcal M_r$, an arm `i` of positive gap and an IMED learner: $\mathbb E N_i(T)/\log T\to
1/\mathcal K_{\inf}(\nu_i,m^\star)$, and $\mathcal K_{\inf}(\nu_i,m^\star;\mathcal S)=
\mathcal K_{\inf}(\nu_i,m^\star;\mathcal M_r)$ in $[0,\infty]$. Differences: none.

**`imed_tendsto_regret`** (`cor:optimal`(b)). Same setting without `i`: the expected LML regret
divided by $\log T$ tends to $\sum_{i:\Delta_i>0}\Delta_i/\mathcal K_{\inf}(\nu_i,m^\star)$.
Differences: $R_T$ is the expectation of $\sum_{t<T}\Delta_{A_t}$, equal to the paper's
$\sum_a\Delta_a\mathbb E N_a(T)$.

**`ufc_lower_bound`** (`cor:optimal`(b)). For $r\ge2$, every learner uniformly fast convergent on
$\mathcal M_r^\alpha$ and every Markov kernel of $\mathcal M_r^\alpha$: for every arm of positive
gap and every $c<1/\mathcal K_{\inf}(\nu_i,m^\star;\mathcal M_r)$, eventually
$c\log T\le\mathbb E N_i(T)$; and for every $c<\sum_{i:\Delta_i>0}\Delta_i/\mathcal
K_{\inf}(\nu_i,m^\star)$, eventually $c\log T\le\mathbb E R_T$. Differences: the "smallest possible
$\liminf$" sentence is read as this lower bound (its attainment is `imed_tendsto_regret`); "in
particular every consistent one" is not separate, since consistency implies uniform fast
convergence.

**`counter_power`** (`thm:counter`(i)). Two arms `a₁ ≠ a₂`, a Markov kernel with
$\nu_{a_1}\in\mathcal S$ of mean in $(0,1)$ and $\nu_{a_2}=\delta_0$, reals $1<q<2$, $\kappa>0$,
$y_0>0$ with $\kappa y^{-q}\le\nu_{a_1}((-\infty,-y])$ for $y\ge y_0$: there is $T_0$ such that
every IMED learner has $\kappa2^q/(64e^q)\,T^{2-q}\le\mathbb E N_{a_2}(T)$ for $T\ge T_0$.
Differences: $T_0$ is uniform in the tie rule (decision 12).

**`counter_square`** (`thm:counter`(ii)). Same two-arm instance with
$\kappa y^{-2}\le\nu_{a_1}((-\infty,-y])\le\kappa'y^{-2}$ for $y\ge y_0$, $0<\kappa\le\kappa'$:
$\mathcal K_{\inf}(\delta_0,m)=\log(1/(1-m))$ for the mean $m$ of $\nu_{a_1}$, and every IMED
learner has, for every $c<1/\log(1/(1-m))+\kappa/(4e)$, eventually $c\log T\le\mathbb E
N_{a_2}(T)$. Differences: the `liminf` in eventual form.

**`pareto_law`** (`cor:pareto`). For $q>1$ and $0<\varpi<(q-1)/(2q-1)$: `paretoLowerLaw q ϖ` is in
$\mathcal S$, its mean is $1-\varpi(2q-1)/(q-1)$, which lies in $(0,1)$, and for every real $r$,
$|x|^r$ is integrable under it if and only if $r<q$. Differences: $r$ ranges over all reals (the
paper gives no range; for $r\le0$ both sides hold).

**`pareto_regret_power`** (`cor:pareto`(a)). Two arms, $1<q<2$, $\varpi$ in the range, a Markov
kernel with $\nu_{a_1}=P_{q,\varpi}$ and $\nu_{a_2}=\delta_0$, and an IMED learner: eventually
$m\varpi2^qe^{-q}T^{2-q}/64\le\mathbb E R_T$, $m$ the mean of $\nu_{a_1}$. Differences: none.

**`imed_not_isConsistent`** (`cor:pareto`(a)). Two arms and $0<p<1$: no IMED learner is consistent
on the class of kernels with laws in $\mathcal S_{1+p}$. Differences: none.

**`pareto_square`** (`cor:pareto`(b)). Two arms, $0<\varpi<1/3$, $\nu=(P_{2,\varpi},\delta_0)$ and
an IMED learner: for every $c<m(1/\log(1/(1-m))+\varpi/(4e))$, eventually $c\log T\le\mathbb E R_T$;
and for every class $\mathcal C\subseteq\mathcal S$ containing $P_{2,\varpi}$ and every probability
law with $Q(\{0,1\}^c)=0$: $\mathcal K_{\inf}(\delta_0,m;\mathcal C)=\log(1/(1-m))$, and for every
$c<1/\mathcal K_{\inf}(\delta_0,m;\mathcal C)+\varpi/(4e)$, eventually $c\log T\le\mathbb E
N_{a_2}(T)$. Differences: the last sentence of (b) (comparison with the constant of the cited
Theorem `cite:GMS19-thm1`) is not a separate statement.

**`pareto_example_class`** (`cor:pareto`(b)). For $0<\varpi<1/3$:
$\bigcap_{r\in[1,2)}\mathcal S_r\subseteq\mathcal S$, it contains $P_{2,\varpi}$ and every
probability law with $Q(\{0,1\}^c)=0$. Differences: the paper's $\bigcap_{r<2}$ ranges over the
$r\ge1$ for which $\mathcal S_r$ is defined.

## Open problems

- None of the nodes frozen so far seems false or ill-posed.
- **Non-vacuity of `ufc_lower_bound`.** Its hypotheses need a learner uniformly fast convergent
  on $\mathcal M_r$; the library has none proved on a class of laws unbounded below except through
  the frozen claim `imed_isConsistent`. The witness
  `Incognita.P004.ufc_lower_bound_satisfiable` is therefore conditional: it takes as hypothesis
  that `imed` is uniformly fast convergent on $\mathcal M_2$, and gives the joint instance
  ($r=2$, `imed`, $(\delta_{1/2},\delta_0)$ with its suboptimal arm). Once
  `Incognita.P004.imed_isConsistent` is proved, `prove` can add the unconditional witness.
- The lemmas and the proposition of the appendices are frozen in the next statements pull
  request.
