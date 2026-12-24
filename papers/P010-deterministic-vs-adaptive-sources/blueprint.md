# Blueprint of P010-deterministic-vs-adaptive-sources

Lean names of the paper's nodes. Statuses are computed by the audit, not stored here.

| Label | Kind | Lean name | Notes |
|---|---|---|---|
| def:instance | definition | `Incognita.TransferBandits.unitBandits`, `bestMean` | reused from P003 (and P002 for `bestMean`); an instance is a Markov kernel `ν : Kernel α ℝ` of `unitBandits α`, means `(ν k)[id]`, `μ⋆ = bestMean ν`, `Δ_k = bestMean ν - (ν k)[id]`; suboptimal is `∃ b, (ν a)[id] < (ν b)[id]`; `Ber(p)` is Mathlib's `bernoulliMeasure 1 0 p` |
| def:source | definition | `Incognita.TransferBandits.SourceSpace`, `sourceMeasure`, `IsSizeRule`, `IsSourceStrategy`, `Source`, `sourceData`, `constSize` | reused from P003 |
| def:game | definition | `Incognita.TransferBandits.TransferAlgorithm`, `onlineKernel`, `gameMeasure`, `onlineCount` | reused from P003; `Q^T_{π(s),ν}` is `onlineKernel π ν T s` |
| def:classes | definition | `Incognita.TransferBandits.meanBand`, `IsConsistent`, `IsConsistentAgainst`, `deterministicStrategies`, `priorGameStrategies` | `𝒫_L`, `𝒞_L` reused from P003; `𝒞^det_L = IsConsistentAgainst L deterministicStrategies`, `𝒞^game_L = IsConsistentAgainst L priorGameStrategies` (new, `Incognita/TransferBandits/SourceClasses.lean`) |
| def:prior-game | definition | `Incognita.TransferBandits.PriorStrategy`, `PriorStrategy.counts` | reused from P003 |
| def:bcucb | definition | `Incognita.TransferBandits.TransferAlgorithm.bcucb`, `bcucbArm`, `bcucbIndex`, `bcucbCap`, `blockMean`, `bcucbBlock`, `bcucbMargin` | new, `Incognita/TransferBandits/BlockCappedUCB.lean`; `UCB_k(t)` is `Incognita.BatchedBandits.ucbIndex`, the tie rule `Incognita.BatchedBandits.firstArgmax` (reused from P006) |
| def:stack | definition | `Incognita.TransferBandits.stackHist` | new |
| def:terms | definition | `Incognita.TransferBandits.onlineTerm`, `capTerm`, `subTerm` | new; `ℓ = ⌈8 log T / Δ_a²⌉₊` is written out in the statements |
| thm:main | frozen | (a) `Incognita.Statements.P010.classes_nested`; (b) `Incognita.Statements.P010.bcucb_fixed_sizes`; (c) `Incognita.Statements.P010.separation` | witnesses `Incognita.P010.classes_nested_satisfiable`, `bcucb_fixed_sizes_satisfiable`, `separation_satisfiable` |
| prop:subpoly | frozen | `Incognita.Statements.P010.subpolynomial_sizes` | witness `Incognita.P010.subpolynomial_sizes_satisfiable` |
| lem:stack | frozen | `Incognita.Statements.P010.stack_model` | witness `Incognita.P010.stack_model_satisfiable`; LML's `Bandits.ArrayModel.isAlgEnvSeq_arrayMeasure` is the same fact for LML's array model (with a randomisation), a possible route for `prove` |
| lem:decomposition | frozen | `Incognita.Statements.P010.decomposition` | witness `Incognita.P010.decomposition_satisfiable` |
| lem:termA | frozen | `Incognita.Statements.P010.online_term` | witness `Incognita.P010.online_term_satisfiable`; P007's `Incognita.P007.prob_underestimate_le` (the same bound for UCB) may serve |
| lem:termB | frozen | `Incognita.Statements.P010.cap_term` (the bound at each `t`, and `0.65`); `Incognita.Statements.P010.cap_term_sum` (the expectation by the series, and the series by `0.65`) | witnesses `Incognita.P010.cap_term_satisfiable`, `cap_term_sum_satisfiable`; `cap_term_sum` resolves SC1 |
| lem:termC | frozen | `Incognita.Statements.P010.sub_term` | witness `Incognita.P010.sub_term_satisfiable` |
| cite:INC-P003-lem:prior-game | cited | `Incognita.Statements.P003.constSize_isSizeRule`, `Incognita.Statements.P003.priorCounts_isSizeRule` | not frozen here (cited result); proofs `Incognita.P003.constSize_isSizeRule`, `Incognita.P003.priorCounts_isSizeRule` |
| cite:INC-P003-lem:mixture | cited | `Incognita.Statements.P003.mixture_over_source` | not frozen here; proof `Incognita.P003.mixture_over_source` |

## Proofs

| Label | Lean proof | Module | Steps (lemmas the paper does not state) |
|---|---|---|---|
| thm:main (a) | `Incognita.P010.classes_nested` | `Incognita/P010/ClassesNested.lean` | `Incognita.TransferBandits.PriorStrategy.exists_counts_eq` (constant sizes are the counts of a non-adaptive prior game), `deterministicStrategies_subset_priorGameStrategies` |
| prop:subpoly | `Incognita.P010.subpolynomial_sizes` | `Incognita/P010/SubpolynomialSizes.lean` | `lintegral_onlineCount_le_card_mul`, `integral_onlineCount_le_card_mul` (the display of the proof, one horizon), `eventually_pow_le_rpow` (`(n̄(T)+1)^K ≤ T^{α/2}` eventually) |
| lem:termB | `Incognita.P010.cap_term` | `Incognita/P010/CapTerm.lean` | `bcucbMargin_pos`, `measureReal_bcucbCap_lt_le` (the display), `sum_Ico_one_div_sq_le` (`∑_{t≥2} t^{-2} = π²/6 - 1 ≤ 0.65`), `measurable_bcucbCap_constSize` |
| lem:termB (the bound by the series) | `Incognita.P010.cap_term_sum` | `Incognita/P010/CapTermSum.lean` | `sum_Ico_one_div_sq_le_tsum` (`∑_{t = K}^{T-1} t^{-2} ≤ ∑_{t ≥ 2} t^{-2}`), `tsum_one_div_sq_le` (`∑_{t ≥ 2} t^{-2} ≤ 0.65`, from the finite sums of `sum_Ico_one_div_sq_le`); the bound at each round is `cap_term` |
| lem:decomposition | `Incognita.P010.decomposition` | `Incognita/P010/Decomposition.lean` | `take_stackHist`, `stackHist_apply_fst` (the stack model round by round), `onlineCount_take` |
| lem:termA | `Incognita.P010.online_term` | `Incognita/P010/OnlineTerm.lean` | `integral_onlineKernel_eq_integral_trajMeasure` (`Q^T_{π(s),ν}` read as LML's law of the trajectory, instead of the stack model of lem:stack), `ucbIndex_history`, `pullCount_ne_zero_of_ucbIndex_lt` (an arm never pulled has index `√(2 log t) > 1`), `prob_underestimate_le_cube` (the display, for every algorithm), `sum_Ico_one_div_cube_le` (`∑_{t ≥ 2} t^{-3} ≤ 1/4` by telescoping), `onlineTerm_histPairs_le`, `measurable_onlineTerm` |
| lem:termC | `Incognita.P010.sub_term` | `Incognita/P010/SubTerm.lean` | `subTerm_histPairs_le` (distinct counts `u ∈ [ℓ, T)`, P007's `sum_filter_action_le`), `exp_neg_le_inv_pow_four` (`e^{-u Δ_a²/2} ≤ T^{-4}`), `measurable_subTerm`; Hoeffding at a fixed count is P007's `prob_exists_pullCount_eq_and_le_sumRewards_sub_le` |
| thm:main (c) | `Incognita.P010.separation` | `Incognita/P010/Separation.lean` | `exists_switchGame`, `state_switchGame`, `counts_switchGame` (the game of "The game": it pulls `a₁` until a block of `b` zeros ending at a multiple of `b`, then `a₂`; `Incognita/P010/SeparationGame.lean`), `sourceMeasure_noZeroBlock`, `one_sub_pow_pow_le_exp` (`P'(G^c) = (1 - w^b)^J ≤ e^{-T}`), `le_onlineCount_of_zeroBlock` ("The online game on `G`", for one source data and one history; `Incognita/P010/SeparationOnline.lean`), `ae_onlineKernel_reward_mem` (the rewards of almost every history lie in the supports of the laws, instead of the stack model), `integral_onlineCount_switchGame_ge` (the bound at one horizon, by the mixture `lintegral_onlineCount_gameMeasure`); non-consistency with `c = 1` |
| thm:main (b) | `Incognita.P010.bcucb_fixed_sizes` | `Incognita/P010/FixedSizes.lean` | `exists_stackHist_eq` (a history that follows `f` is `stackHist f X` for some stacks `X`), `ae_onlineKernel_follows` (almost every history of the game follows the learner's choices), `integral_onlineCount_bcucb_le` (the bound at one source data: lem:decomposition almost surely, lem:termA, lem:termC), `measurable_capTerm_constSize`; the mixture is `lintegral_onlineCount_gameMeasure`; lem:stack is not used |
| lem:stack | `Incognita.P010.stack_model` | `Incognita/P010/StackModel.lean` | `measurable_of_policy_eq_dirac` (the choices `f n` are measurable, since `π` is a kernel), `state_snd_eq_stackHist` (the prior game that plays `f` is the stack model), `measurable_stackHist`, `onlineKernel_apply_eq_map_stackHist` (the law on the product space `⊗_k ⊗_u ν_k`: the round-by-round independence argument of the paper is P000's `Incognita.P000.isAlgEnvSeq_stackRun`, then `onlineKernel_ofAlgorithm_apply`), `map_stacks_eq_infinitePi` (independent stacks `X k u ∼ ν k` have the product law); `hK` and the support of `ν` in `[0, 1]` are not used |

## Modelling decisions

The conventions of P003 (`papers/P003-transfer-setting/blueprint.md`, decisions 1–11) are kept:
arms are a finite type `α` with `2 ≤ Fintype.card α`, instances are kernels of `unitBandits α`,
the source space, size rules, source data and transfer learners are P003's, rounds and stack
indices are 0-based, expectations of counts are Bochner integrals in `ℝ`, and a source strategy
is indexed by every `T : ℕ` (the paper's `T ≥ 1`).

1. **The three classes.** `𝒞_L` is P003's `IsConsistent L`. The paper's "`ℛ`-consistent" is the
   new `IsConsistentAgainst L ℛ π`, verbatim P003's `IsConsistent` with the quantifier over source
   strategies restricted to `ℛ` (`isConsistentAgainst_setOf_isSourceStrategy_iff`: with `ℛ` the
   set of all strategies it is `IsConsistent`). `𝒞^det_L` uses `deterministicStrategies`
   (`ρ T = constSize (n T)`), `𝒞^game_L` uses `priorGameStrategies` (`ρ T = (g T).counts (T' T)`,
   the game itself may depend on `T`, as the game of item (c) does). P008's `IsConsistentOn`
   parametrises the set of instances, not of strategies, so it does not do; LMLExplore and LML
   have no source phase.
2. **The order of the arms.** `BC-UCB` uses the order of `[K]` (first `K` rounds, tie rule
   `min argmax`), so its definition takes an enumeration `e : Fin K ≃ α`, as P006's `UCB`
   (`Incognita.BatchedBandits.ucbAlg`) does; the statements quantify over every `e`
   (`Fin (Fintype.card α) ≃ α`). The first maximiser is P006's `firstArgmax`.
3. **The index.** `UCB_k(t)` is P006's `Incognita.BatchedBandits.ucbIndex` of the history of the
   first `t` rounds (`empMean' + √(2 log t / max(N_k, 1))`, equal to the paper's for `t ≥ K`).
   `w = bcucbMargin L = (1 - ⨆ k, L k) / 4`, `b_t = bcucbBlock L t = ⌈log t / w²⌉₊`, the block mean
   `blockMean s b k` averages the values of indices `n_k - b ≤ j < n_k` (0-based), the cap
   `bcucbCap` is `EReal`-valued (`⊤` when `n_k < b_t`), and the index `bcucbIndex` is real, equal
   to `min (UCB, cap)` (`coe_bcucbIndex`). `BC-UCB` is deterministic (`Kernel.deterministic` of
   `bcucbArm`).
4. **The stack model.** A deterministic bandit algorithm is given by choice functions
   `f n : (Fin n → α × ℝ) → α`; `stackHist f X n` is its history in the stack model with
   realisation `X : α → ℕ → ℝ` (the pull following `u` earlier pulls of `k` returns `X k u`). In
   lem:stack the bandit algorithm is a transfer learner `π` at a source data `s` whose kernels at
   `s` are the Dirac masses at `f n h` (the paper uses the lemma for `π(s)`), the stack model is a
   probability space with measurable, independent `X k u ∼ ν k`, and the conclusion is an equality
   of laws with `onlineKernel π ν T s`. In lem:decomposition "every realisation of the stacks" is
   every `X`, and the history of `BC-UCB` at `s` is `stackHist (fun n h ↦ bcucbArm e L n (s, h)) X T`.
5. **The counting terms** are functions of the online history (`onlineTerm`, `subTerm`) or of the
   source data (`capTerm`); the paper's rounds `t = K, …, T - 1` are the history lengths
   `t ∈ [K, T)`, and the prefix of length `t` of a history `h` of `T` rounds is Mathlib's
   `Fin.take t _ h`. The level `m` is `μ⋆ = bestMean ν`; "`k⋆` optimal" is
   `(ν k⋆)[id] = bestMean ν`. lem:termA and lem:termC are expectations under `onlineKernel (bcucb e L) ν T s`
   (the paper's `E_{π(s),ν}`), for every `s : Source α`; lem:termB is under `sourceMeasure ν'`,
   with the source data `sourceData (constSize n)`.
6. **Item (c).** The paper's arms `1` and `2` are any two distinct arms `a₁ ≠ a₂` (P003 decision 1);
   the paper's pair `(ν, ν')` with `ν = ν'` is one kernel `ν` with the prescribed laws on `a₁`,
   `a₂` and the other arms. `Ber(1 - w)` is `bernoulliMeasure 1 0 (projIcc 0 1 _ (1 - w))`. The
   conclusion lists the claims of the item: `(ν, ν) ∈ 𝒫_L`, `a₂` suboptimal, the existence of the
   games (with `T' T = 0` for `T ≤ 2`) and the lower bound for `T ≥ 3`, `BC-UCB ∉ 𝒞^game_L`,
   `BC-UCB ∉ 𝒞_L` (the proof's last sentence, used for `𝒞_L ⊊ 𝒞^det_L`), and the two strict
   inclusions as `⊂` of sets of learners.
7. **Statements with several items.** thm:main gets one theorem per item; the "in particular"
   claims are conjuncts of their item. lem:termB has two statements: `cap_term` (the bound at each
   `t ≥ 2` and the bound `0.65` on the expectation) and, for the middle term of its display (SC1),
   `cap_term_sum`, with the same hypotheses: `E'[E_cap] ≤ ∑_{t ≥ 2} t^{-2}` and
   `∑_{t ≥ 2} t^{-2} ≤ 0.65`. The series is Mathlib's `∑'` in `ℝ` over the subtype
   `{t : ℕ // 2 ≤ t}`, without a shift of the index; it converges, so `∑'` is its sum and not the
   default value `0`. No new definition. Route for `prove`: the proof of `cap_term` bounds the
   expectation by `∑_{t ∈ [K, T)} 1 / t²` (`measureReal_bcucbCap_lt_le`), a finite part of the
   series, whose value is `π²/6 - 1` (Mathlib's `hasSum_zeta_two`).
8. **Hypotheses kept.** Every statement keeps the paper's hypotheses, including those that its
   proof does not use (`L ∈ (0,1)^K` in item (a), the suboptimal arm `a` in lem:termA and
   lem:termB, "as in Definition def:terms"). The statements whose objects need no enumeration or
   decidable equality omit them (`cap_term`, `stack_model`, `subpolynomial_sizes`).

## Back-translations

Read from the Lean alone (definitions unfolded), then compared with the paper's node.

- **`classes_nested`** (thm:main (a)). For a finite type of at least two arms and `L` with values
  in `(0,1)`: every learner consistent (for every pair of `𝒫_L`, every suboptimal arm and every
  `c > 0`, `E[N_a(T)] / T^c → 0`) against every source strategy is consistent against every
  sequence of counts of prior bandit games `(g T).counts (T' T)`, and every learner consistent
  against those is consistent against every sequence of constant sizes `n T`. Same.
- **`bcucb_fixed_sizes`** (thm:main (b)). For at least two arms enumerated by `e` and `L ∈ (0,1)^α`:
  for every pair `(ν, ν') ∈ 𝒫_L`, sizes `n`, arm `a` with a larger mean elsewhere and `T ≥ 3`, the
  expected number of pulls of `a` in `T` rounds of the learner `BC-UCB(e, L)`, whose source is the
  first `n_k` values of each stack, is at most `8 log T / (max_k μ_k - μ_a)² + 2`; and `BC-UCB(e, L)`
  is consistent against every sequence of constant sizes. Same.
- **`separation`** (thm:main (c)). For at least two arms enumerated by `e`, `L ∈ (0,1)^α`,
  `w = (1 - max L)/4`, two distinct arms `a₁, a₂`, and a kernel `ν` with `ν a₁` the law on `{0, 1}`
  with mass `1 - w` at `1`, `ν a₂ = δ_{1-2w}` and `ν k = δ_0` otherwise: `(ν, ν) ∈ 𝒫_L`, `a₂` has a
  smaller mean than some arm, there are prior games `g T` and round numbers `T' T` (zero for
  `T ≤ 2`) such that for `T ≥ 3` the expected number of pulls of `a₂` by `BC-UCB(e, L)` with source
  sizes the counts of `g T` over `T' T` rounds and target and source `ν` is at least
  `(1 - e^{-T})(T - 1 - (K - 2)(1 + 8 log T))`; `BC-UCB(e, L)` is consistent neither against prior
  games nor against all source strategies; and the sets of learners consistent against prior games,
  and against all strategies, are strict subsets of the set of learners consistent against constant
  sizes. Same, with arms `1, 2` any two distinct arms.
- **`subpolynomial_sizes`** (prop:subpoly). For at least two arms, `L > 0`, a learner consistent
  against constant sizes, `(ν, ν') ∈ 𝒫_L`, a source strategy `ρ` with `ρ T ω k ≤ n̄(T)` everywhere
  and `log (n̄(T) + 1) / log T → 0`: for every suboptimal arm `a` and `c > 0`,
  `E[N_a(T)] / T^c → 0` under `ρ`. Same (the exponent `α` is named `c`).
- **`stack_model`** (lem:stack). For at least two arms, a transfer learner `π` and a source data
  `s` at which `π`'s kernels are the Dirac masses at `f n h`, `ν ∈ 𝒫^K`, and measurable random
  variables `X k u` on a probability space, independent over `(k, u)` with `X k u ∼ ν k`: the law of
  the history of `T` rounds of the stack model (round `n` pulls `f n` of the previous history and
  gets `X` of the pulled arm at its number of earlier pulls) is `onlineKernel π ν T s`. Same, with
  the deterministic bandit algorithm written as `π` at `s`.
- **`decomposition`** (lem:decomposition). Under the hypotheses of def:terms (`L ∈ (0,1)^α`,
  `(ν, ν') ∈ 𝒫_L`, `a` suboptimal, `(ν k⋆)[id] = μ⋆`, `T ≥ 3`), for every `s` and `X`, the history
  `h` of `BC-UCB(e, L)` at `s` in the stack model with realisation `X` satisfies
  `N_a(h) ≤ ℓ + #{t ∈ [K,T) : UCB_{k⋆}(t) < μ⋆} + #{t ∈ [K,T) : Γ_{k⋆}(t) < μ⋆} +
  #{t ∈ [K,T) : A_t = a, N_a(t) ≥ ℓ, UCB_a(t) ≥ μ⋆}` with `ℓ = ⌈8 log T / Δ_a²⌉`. Same.
- **`online_term`** (lem:termA). Same hypotheses; for every `s`, the expectation of
  `#{t ∈ [K,T) : UCB_{k⋆}(t) < μ⋆}` under the law of the history of `BC-UCB(e, L)` at `s` on `ν` is
  at most `1/4`. Same.
- **`cap_term`** (lem:termB). Same hypotheses (no enumeration); for every `n`: for every `t ≥ 2`,
  `P'_{ν'}(Γ_{k⋆}(t) < μ⋆) ≤ 1/t²` for the source data of the constant sizes `n`, and the
  `P'_{ν'}`-expectation of `#{t ∈ [K,T) : Γ_{k⋆}(t) < μ⋆}` is at most `0.65`. Same, without the
  middle term `∑_{t≥2} t^{-2}`, which is in `cap_term_sum`.
- **`cap_term_sum`** (lem:termB, the middle term of the display). Same hypotheses as `cap_term`; for
  every `n`, the `P'_{ν'}`-expectation of `#{t ∈ [K,T) : Γ_{k⋆}(t) < μ⋆}`, for the source data of
  the constant sizes `n`, is at most the sum of `1/t²` over the integers `t ≥ 2`, and this sum is at
  most `0.65`. Same; with `cap_term`, all of the lemma.
- **`sub_term`** (lem:termC). Same hypotheses; for every `s`, the expectation of
  `#{t ∈ [K,T) : A_t = a, N_a(t) ≥ ℓ, UCB_a(t) ≥ μ⋆}` under the law of the history of
  `BC-UCB(e, L)` at `s` on `ν` is at most `1/T³`. Same.

## Open problems

None: every result of the paper (thm:main (a)–(c), prop:subpoly, lem:stack, lem:decomposition,
lem:termA–C) is frozen; the two cited lemmas of P003 are already frozen and proved there.
