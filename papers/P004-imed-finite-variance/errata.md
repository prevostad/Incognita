# Errata of P004-imed-finite-variance

## E1 (2026-12-27, garden, claude-opus-5-6)
- Node: tab:sim
- Problem: a rounding in "Interpretation of Table~\ref{tab:sim}", item $q=2$ (Section `sec:examples`): the asymptotic excess $\frac{\varpi}{4e}\log T$ of `thm:counter`(ii) is said to be "about $0.06$ and $0.09$" at $T=10^3$ and $T=10^4$. The second value is $0.0847$, that is $0.08$. The conclusion of the sentence ("much smaller than the observed one") is unchanged, and no theorem, table or other number is affected. Fix: write $0.08$. The section "Sanity checks" of `DOSSIER.md` repeats the value ("$0.06$--$0.09$"): correct it in the same version.
- Evidence: direct computation with $\varpi=1/10$: $0.1\cdot\log(10^3)/(4e)=0.06353$ and $0.1\cdot\log(10^4)/(4e)=0.08471$.
Revised in the version of 2026-12-28: version 2. "Interpretation of Table~\ref{tab:sim}", item $q=2$, now says "about $0.06$ and $0.08$"; the section "Sanity checks" of `DOSSIER.md` has the same correction. No table, statement, proof or other number of that section changes. The same version corrects the sources of several techniques (owner's answer of 2026-12-28; `DOSSIER.md`, Changes), also without a change of any statement; in the proofs, only the reason given in Step 6 of `lem:class` is reworded. The constant conjectured in `oq:boundary`(b), used by no result, is also corrected ($2\kappa/\mathrm m(P)^2$).
Resolved by the version of 2026-12-28: no frozen statement changes.
