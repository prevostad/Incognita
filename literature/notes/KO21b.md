# KO21b: Asymptotic performance of Thompson sampling in the batched multi-armed bandits

| | |
|---|---|
| Work | C. Kalkanlı, A. Özgür, *Asymptotic Performance of Thompson Sampling in the Batched Multi-Armed Bandits*, arXiv preprint, 2021 (proceedings version: IEEE ISIT 2021, see `bibliography.json`) |
| Identifiers | arXiv:2110.00158 (v1, "1 Oct 2021" in the margin of p. 1) |
| Read | arXiv:2110.00158v1 PDF, page images of pp. 1–4: abstract, §I, §II.A "Batched Multi-Armed Bandit" with (1)–(2), §II.B with Algorithm 1 and (3)–(5), §III.A Theorem 1 with (6) and the discussion after it with (7), §III.B iPASE with (8) and Theorem 2, §IV, start of §V. Not read: §V onwards, appendices |
| By, date | Claude Opus 5.5 (bibliographer), 2026-12-03. An earlier reading of the whole paper (revise P000, 2026-11-14) is recorded in `index.md` |

## Results

### Setting (§II.A, p. 2), verbatim extracts

- "We have $I\in\mathbb Z^+$ many arms, where each consecutive pull of the $i^{th}$ arm produces i.i.d. rewards
  $\{Y_{i,t}\}_{t=1}^\infty$ such that $\mathbb E[Y_{i,1}]=\mu_i\in\mathbb R$, $\mathbb E[(Y_{i,1}-\mu_i)^2]=\sigma_i^2<\infty$. These $\{\mu_i\}$ are assumed to be unknown
  deterministic parameters." **The rewards are not assumed Gaussian: only i.i.d. with a finite
  variance.** The agent "presumes that the system parameters, $\{\mu_i\}$, and the noise terms, $\{Y_{i,t}-\mu_i\}$,
  are mutually independent standard normal random variables" (§II.B): Thompson sampling with Gaussian
  priors and a unit-variance Gaussian likelihood, whatever the true laws; "In this setting, we let
  $\mu_1>\mu_i$ for $i\ge2$" (unique best arm).
- Batches: "there are batch end points $0=T_0<T_1<\ldots$, and the actions the agent plays in the batch cycle
  of $[T_{j-1}+1,T_j]$ can depend only on the information presented in $\mathcal H_{T_{j-1}}$ for any $j\in\mathbb Z^+$." Two
  assumptions: "Adversarial batching: $T_j$ is chosen by an adversary at time $T_{j-1}$ upon observing
  $\mathcal H_{T_{j-1}}$, and revealed to the agent"; "Adaptive batching: $T_j$ is chosen by the agent at time $T_{j-1}$ upon
  observing $\mathcal H_{T_{j-1}}$." "In addition, we assume that the agent receives feedback from the system
  infinitely often, i.e $b(t)\to\infty$, similarly $B(t)\to\infty$, almost surely as $t\to\infty$."
- Regret (1): the random "cumulative regret" $R(T)=\sum_{t=1}^TY_{1,t}-Y_{A_t,t}=\sum_{i=2}^I\sum_{t=1}^T\mathbb 1_{\{A_t=i\}}(Y_{1,t}-Y_{i,t})$.
- Algorithm 1 (p. 3): $\theta_i(t)\sim\mathcal N(\hat\mu_i(T_{j-1}),\hat\sigma_i^2(T_{j-1}))$ with
  $\hat\mu_i(T)=\frac{\sum_{t=1}^T\mathbb 1_{\{A_t=i\}}Y_{i,t}}{1+N_i(T)}$, $\hat\sigma_i^2(T)=\frac1{1+N_i(T)}$, updated at batch ends only.

### Main results (§III, pp. 3–4), verbatim

- **Theorem 1.** "Given that the adversarially chosen batching scheme satisfy
  $$\mathbb P\Bigl(\limsup_{j\to\infty}\log_{T_j}(T_{j+1}-T_j)<1\Bigr)=1,\qquad(6)$$
  the cumulative regret, $R(T)$, of the Thompson sampling agent satisfies the following limit almost
  surely: $\lim_{T\to\infty}\frac{R(T)}{\log(T)}=\sum_{i=2}^I\frac2{\Delta_i}$."
  The text after it: "if the batching structure is fixed and given ahead of time, […] the condition (6)
  reduces to $\limsup_{j\to\infty}\log_{T_j}(T_{j+1}-T_j)<1$. This condition requires the batch sizes to have a
  subexponential growth rate"; "the condition will be satisfied if $T_j$'s increase polynomially, i.e.
  $T_j=j^p$ for any fixed $p>0$, while an exponential growth rate would violate the condition." Compared
  with Korda et al. (7): for $Y_{i,t}\sim\mathcal N(\mu_i,1)$, $KL(i,1)=\Delta_i^2/2$, so the constant $2/\Delta_i$ is the
  sequential optimal one for unit-variance Gaussian rewards.
- **Theorem 2** (iPASE, batch size $T_{j+1}-T_j=\lfloor1/\mathbb P_2(T_j)\rfloor$ (8)): "The cumulative regret, $R(T)$, and the
  number of completed batch cycles, $B(T)$, of Thompson sampling with iPASE satisfy the following
  inequalities almost surely: $\limsup_{T\to\infty}\frac{R(T)}{\log(T)}\le\sum_{i=2}^I\frac2{\Delta_i}$, and
  $\limsup_{T\to\infty}\frac{B(T)}{\log(T)}\le\sum_{i=2}^I\frac2{\Delta_i^2}$." Proved in the paper for two arms only ("We
  provide the proof of this theorem in the case of two-armed bandits at the end of this paper").

## Techniques

Not read in this session (§V and the appendices). §II.B: the selection probabilities are constant
within a batch, (3), so the measurement effort $S_i(T_j)$ is a sum over batch cycles, (4)–(5).

## Where Incognita uses it

- `papers/P000-hy-unknown-imposed-grid/`: "Imposed batches" in the related work (Theorem 1 and (6),
  Section II.A), Table `tab:related`, the batched Thompson sampling baseline of the experiments
  (Algorithm 1). **Discrepancy:** Table `tab:related` gives the class of [KO21b, Theorem 1] as "Gaussian,
  unit variance", and the summary after the table says these results "need $x=1$ and Gaussian rewards";
  as printed, Theorem 1 assumes only i.i.d. rewards with finite variance (the Gaussian law is the
  learner's working model, and $2/\Delta_i$ is optimal only for unit-variance Gaussian rewards, as the
  paragraph "Imposed batches" of P000 says). Condition (6) is copied correctly by P000.
- `papers/P006-batched-setting/`: Section II.A (adversarial batch ends).
- `papers/P019-sequential-to-batched/`: `sec:related` with Table `tab:comparison` (Theorem 1: the first-order constant for finite variance when $x=1$,
  almost surely); baseline of the experiments.
