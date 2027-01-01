# CKNY08: Incremental medians via online bidding

| | |
|---|---|
| Work | M. Chrobak, C. Kenyon, J. Noga, N. E. Young, *Incremental Medians via Online Bidding*, Algorithmica 50(4), 455–478, 2008 |
| Identifiers | DOI 10.1007/s00453-007-9005-x, arXiv cs/0504103 (v1 27 Apr 2005, v3 28 May 2020) |
| Read | arXiv version: §1 (definition of online bidding, Theorems 1 and 2 with their attribution); §2: proofs of Theorem 1(a) and (b), beginning of the proof of Theorem 2(a), proof of Theorem 2(b) with Lemma 1 (linear programme and its dual), beginning of Lemma 2; §1, paragraph on incremental fractional medians; §6: Lemma 7 (statement), Theorem 11 with its proof. Not read: the other sections on medians, the conference version (LATIN 2006), the journal version |
| By, date | Claude Opus 5.6 (write-paper, P018), 2026-12-27. Claude Opus 5.6 (bibliographer), 2027-01-01: §2, Lemmas 1 and 2 in full with their proofs, text layer |

## Results

- **Definition (online bidding), verbatim.** "An algorithm repeatedly submits "bids" $b\in\mathbb R_+$, until it submits a bid $b$
  that is at least as large as some unknown threshold $T\in\mathbb R_+$. The algorithm's cost is the sum of the submitted bids. The
  algorithm is $\beta$-competitive if, for any $T\in\mathbb R_+$, its cost is at most $\beta T$ (or, if the algorithm is randomized,
  its expected cost is at most $\beta T$)."
- **Theorem 1 [folklore], verbatim.** "(a) The online bidding problem has a deterministic 4-competitive algorithm. […] (b) The
  online bidding problem has a randomized $e$-competitive algorithm."
- **Theorem 2, verbatim.** "(a) [folklore] No deterministic algorithm for online bidding is less than 4-competitive, even when
  restricted to instances of the form $U=[n]$ for some integer $n$. (b) No randomized algorithm for online bidding is less than
  $e$-competitive, even when restricted to instances of the form $U=[n]$ for some integer $n$."

- **Theorem 11, verbatim.** "If the distance function is metric then there is a deterministic polynomial-time algorithm that produces
  a $2e$-cost-competitive incremental fractional median."

## Techniques

- Proof of Theorem 1(b): the algorithm "picks a real number $\xi\in[0,1)$ uniformly at random, then produces the set of bids
  $\mathcal B=\{0\}\cup\{e^\xi e^i:i\in\mathbb Z\}$".
- Proof of Theorem 2(b): the randomised problem on $[n]$ is relaxed to a linear programme (Lemma 1), and a feasible solution of
  the dual gives the lower bound, which tends to $e$ with $n$. In detail (pp. 7–9, read on 2027-01-01):
  - *The programme (LP), proof of Lemma 1.* Minimise $\beta$ over $\beta$ and $x(t,b)$, subject to, for all $T\in[n]$,
    $\beta-\sum_{b=1}^n\frac bT\sum_{t=1}^Tx(t,b)\ge0$ and $\sum_{b=T}^n\sum_{t=1}^Tx(t,b)\ge1$, and $x(t,b)\ge0$ for all $t,b\in[n]$. For an algorithm,
    $x(t,b)$ is the probability that $t-1$ and $b$ are consecutive bids, but the programme only asks for nonnegative numbers.
  - *Lemma 1.* If $\mu,\pi:[n]\to\mathbb R_+$ satisfy (2), $\sum_{T=t}^n\frac1T\pi(T)\ge\frac1b\sum_{T=t}^b\mu(T)$ for $1\le t\le b\le n$, then
    $\beta\ge\sum_T\mu(T)/\sum_T\pi(T)$.
  - *Lemma 2, explicit dual variables.* With $n=\lceil U^2\log U\rceil$: $\mu(T)=\alpha/T$ on $[U,U^2]$, $\pi(T)=1/T$ on $[U,U^2\log U]$, both $0$ elsewhere, and
    $\alpha=(1-o(1))e$. The ratio is $(1-o(1))e$.
- Proof of Theorem 11: run the construction with the $e$-competitive randomised bids and take the expectation of the random solution.
  It is a deterministic incremental fractional solution with the same cost. Averaging a random grid into a monotone fractional
  solution is therefore theirs.

## Where Incognita uses it

`papers/P018-structured-prior-data/`: the price $e$ of an unknown horizon with prior data (`thm:price`). The upper bound uses the
average of the random grid of Theorem 1(b) as a deterministic mixture of purchases, as the proof of Theorem 11 does for medians; `lem:bidding` is the programme (LP)
of Lemma 1 on a geometric grid, with its own dual weights.

Our remark (2027-01-01), not in the source. Put $q_b(T)=\sum_{t\le T}x(t,b)$. Then (LP) is exactly the system (B1)–(B3) of `lem:bidding` with the prices
$1,\dots,n$ instead of $\gamma,\dots,\gamma^d$: $q_b$ is nondecreasing in $T$, $\sum_{b\ge T}q_b(T)\ge1$ and $\sum_bb\,q_b(T)\le\beta T$. So the purchases that are
fractional and spread over the stages are already in Lemma 1, and explicit dual variables in Lemma 2. New in P018: the geometric grid and the
non-asymptotic bound for each $d$. See `catalogue/attribution/P018.md`.

Version 2 of P018 (2027-01-01) says so: Section 9 (proof of Lemma 1) and the table of sources (proof of Theorem 2(b), Lemmas 1 and 2).
