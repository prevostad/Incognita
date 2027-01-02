# Statement corrections of P017

Entries `SC<n>` (AGENTS.md §6.6 (a)): what the frozen statements do not yet say of the paper, a mistranslation or
a claim without a frozen statement. Append-only.

## SC1 (2027-01-02, garden, claude-opus-5-6)
- Node: thm:upper
- Problem: no frozen statement says the sentence of the paragraph "Known horizon" after the theorem: "The same proof, with a minimiser for $\VK_K$ rescaled to the horizon $T$, gives a policy with $\RT_T\le\sigma\,\VK_K\sqrt T+\sum_k\Dl_k$ for every $T\ge1$ and all means." `upper_gaussian` is about the anytime policy and the constant $W_K$. The owner answered on 2026-12-30 that this claim has to be frozen and proved.
- Corrected statement: for $K\ge2$, $\sigma>0$ and every $T\ge1$ there is a policy, which may depend on $T$ and $\sigma$ but not on the means, such that $R_T\le\sigma V_K\sqrt T+\sum_k\Delta_k$ for all $\mu\in\mathbb R^K$, on the instance $(\mathcal N(\mu_k,\sigma^2))_k$ (new statement; no frozen statement is replaced). It is proved in the library, with $\sqrt{T-1}$ in place of $\sqrt T$: `Incognita.StochasticBandits.Relations.exists_forall_ofReal_integral_regret_le_value` (`Incognita/StochasticBandits/RelationsP017.lean`).
Resolved by Incognita.Statements.P017.known_horizon (statements pull request).

## SC2 (2027-01-02, garden, claude-opus-5-6)
- Node: thm:lower
- Problem: no frozen statement says the sentence of the paragraph "A fixed ratio of times is enough" after the theorem: "for every $K$ there are $\eta\in(0,1)$, $c>\VK_K$ and $T_0$ such that, for $T\ge T_0$, a policy that is good at all times of $[\eta T,T]$ has a worst-case regret at least $c\,\sbar\sqrt n$ at one of these times $n$." `lower_window` and `strict` are its two ingredients. The claim is outside every labelled result, but it is a mathematical claim on what the learners pay (owner, 2026-12-30, on the paragraph "Known horizon").
- Corrected statement: for $K\ge2$ there is $c>V_K$ such that, for every class that satisfies (R2) with a variance $\bar\sigma^2>0$, there are $\eta\in(0,1)$ and $T_0$ for which, for every $T\ge T_0$ and every policy, which may depend on $T$, some $n\in[\eta T,T]$ has $\sup_{\nu\in\mathcal C^K}R_n(\pi,\nu)\ge c\,\bar\sigma\sqrt n$ (new statement; no frozen statement is replaced). It is proved in the library: `Incognita.StochasticBandits.Relations.exists_fixed_ratio_lower` (`Incognita/StochasticBandits/RelationsP017.lean`).
Resolved by Incognita.Statements.P017.fixed_ratio (statements pull request).
