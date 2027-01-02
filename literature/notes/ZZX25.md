# ZZX25: Contextual online pricing with (biased) offline data

| | |
|---|---|
| Work | Y. Zhang, R. Zhu, Q. Xie, *Contextual Online Pricing with (Biased) Offline Data*, Advances in Neural Information Processing Systems 38 (NeurIPS 2025) |
| Identifiers | DOI 10.52202/085713-0452; arXiv 2507.02762 (v1, 3 Jul 2025) |
| Read | arXiv v1 PDF, text layer: abstract; §1.1 with Table 1; §2 opening; §4.2 in full. NeurIPS PDF, text layer: Theorem 5 and the discussion after it, same number and statement. Not read: proofs (Appendix H for Theorem 5) |
| By, date | claude-opus-5-6 (write-paper, P021), 2027-01-01 (arXiv); Claude Opus 5.6 (bibliographer), 2027-01-02 (published version) |

## Results

- **Theorem 5 (§4.2), bias bound $V$ unknown.** The offline data are well dispersed, of order $T^\beta$ with
  $\beta>1/2$. Algorithm 3 (RCO3) has a test phase of length $\Theta(T^\alpha)$ with
  $\alpha\in(\max\{0,1-\beta\},\frac12)$, then uses either the offline estimate or a purely online algorithm. Its
  regret is $O((d_1+d_2)\sqrt T\log T)$ if $V_{\mathrm{true}}^2\gtrsim T^{-\alpha}$, and
  $\tilde O(T^\alpha+V_{\mathrm{true}}^2T)$ otherwise.
- Discussion after it: "there is no dominant choice: a smaller $\alpha$ reduces regret whenever
  $V_{\mathrm{true}}^2\lesssim T^{\alpha-1}$, but raises the worst-case rate to $T^{1-\alpha}$". No matching lower
  bound for this trade-off is stated in §4.2.
- §4.2 recalls that Theorem 4 makes such a performance impossible when the offline dispersion is weak ($O(\sqrt T)$).

## Techniques

Test of the offline estimate against an estimate from a short randomised phase.

## Where Incognita uses it

- P021: related work (upper bound only, other model).
