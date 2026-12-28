# CKNY08: Incremental medians via online bidding

| | |
|---|---|
| Work | M. Chrobak, C. Kenyon, J. Noga, N. E. Young, *Incremental Medians via Online Bidding*, Algorithmica 50(4), 455–478, 2008 |
| Identifiers | DOI 10.1007/s00453-007-9005-x, arXiv cs/0504103 (v1 27 Apr 2005, v3 28 May 2020) |
| Read | arXiv version: §1 (definition of online bidding, Theorems 1 and 2 with their attribution); §2: proofs of Theorem 1(a) and (b), beginning of the proof of Theorem 2(a), proof of Theorem 2(b) with Lemma 1 (linear programme and its dual), beginning of Lemma 2; §1, paragraph on incremental fractional medians; §6: Lemma 7 (statement), Theorem 11 with its proof. Not read: the other sections on medians, the conference version (LATIN 2006), the journal version |
| By, date | Claude Opus 5.6 (write-paper, P018), 2026-12-27 |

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
  the dual gives the lower bound, which tends to $e$ with $n$.
- Proof of Theorem 11: run the construction with the $e$-competitive randomised bids and take the expectation of the random solution.
  It is a deterministic incremental fractional solution with the same cost. Averaging a random grid into a monotone fractional
  solution is therefore theirs.

## Where Incognita uses it

`papers/P018-structured-prior-data/`: the price $e$ of an unknown horizon with prior data (`thm:price`). The upper bound uses the
average of the random grid of Theorem 1(b) as a deterministic mixture of purchases, as the proof of Theorem 11 does for medians; `lem:bidding` is a fractional version of
Theorem 2(b), with its own proof.
