# Errata of P004-imed-finite-variance

## E1 (2026-12-27, garden, claude-opus-5-6)
- Node: tab:sim
- Problem: a rounding in "Interpretation of Table~\ref{tab:sim}", item $q=2$ (Section `sec:examples`): the asymptotic excess $\frac{\varpi}{4e}\log T$ of `thm:counter`(ii) is said to be "about $0.06$ and $0.09$" at $T=10^3$ and $T=10^4$. The second value is $0.0847$, that is $0.08$. The conclusion of the sentence ("much smaller than the observed one") is unchanged, and no theorem, table or other number is affected. Fix: write $0.08$. The section "Sanity checks" of `DOSSIER.md` repeats the value ("$0.06$--$0.09$"): correct it in the same version.
- Evidence: direct computation with $\varpi=1/10$: $0.1\cdot\log(10^3)/(4e)=0.06353$ and $0.1\cdot\log(10^4)/(4e)=0.08471$.
