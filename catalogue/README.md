# Catalogue

Metadata about the library, used by gardening, by the bibliographer and by the night report. What
can be computed (which statements use a definition, which are locked, proved or refuted) is not
stored here: the audit (`lake exe audit`) computes it.

| Path | Content | Written by |
|---|---|---|
| `definitions/<Name>.toml` | one file per definition of the library: meaning, conventions, checks | `formalize-statements` ([definitions/README.md](definitions/README.md)) |
| `results/<prefix>-<name>.toml` | one proof marker per proved frozen statement (or refutation) | `prove`; **additions only** |
| `attribution/<prefix>.md` | the bibliographer's attribution audit of a verified paper | `bibliographer` |
| `relations.toml` | implications, contradictions, duplicates between results | `garden` |
| `garden.md` | the log of gardening passes, re-checks included (certification level 3) | `garden` |
| `certification.md` | the certification of every paper: level, re-checks, badges, dependencies | **generated** by `scripts/certify.py report` (CI's summary and artifact, the night report); never committed |

## Proof markers: `results/<prefix>-<name>.toml`

Named by the frozen statement `Incognita.Statements.<prefix>.<name>` (also for a refutation).
Written once, when `Incognita.<prefix>.<name>` (or the refutation `<name>_false`) is proved; never
modified or deleted (CI checks that `results/` only receives additions, and the audit fails if a
marked statement is no longer proved, or no longer refuted: "no theorem lost"). The audit reads
only the file name and the `status` line; the other fields are for people and agents
([results/README.md](results/README.md)).

```toml
paper = "P001-one-batch-lower-bound"
label = "thm:main"
statement = "Incognita.Statements.P001.lower_bound"   # the frozen statement
proof = "Incognita.P001.lower_bound"                  # or Incognita.P001.lower_bound_false
status = "proved"                                     # or "refuted" (a proof of ¬ T)
roadmap = "BatchedBandits"
kind = "lower-bound"        # upper-bound, lower-bound, optimality, refutation, identity, other
quantity = "K_a E N_a(t_l) / L_l at batch ends"
class = "rewards in [0,1], m* < 1; every grid; learners consistent at batch ends, every information model"
regime = "asymptotic"       # or non-asymptotic
constant = "1"              # first-order constant; second-order terms if known
date = "2026-11-20"
proved_by = "claude-opus-5-5"
```

Novelty is not stored in the marker (it would need a modification): it is in `attribution/`.

## Attribution audits: `attribution/<prefix>.md`

```
# Attribution audit of <P>

By <model>, <date>. Independent of the scope referee's report, read only after the search.

Paper to correct: <yes | no | owner>

## Verdicts
| Frozen statement | Novelty | Evidence |
| Incognita.Statements.P001.lower_bound | new / rediscovery of [KEY, part] / known: [KEY, part] | … |

## Techniques
| Technique | Node | Earliest source found (part read) | Paper's attribution |

## Queries
- "<query>" (<date>): <what it found>

## Disagreements with the scope referee

Corrected in version <k>: <what changed, and what was left with the reason>
```

`Paper to correct:` is exactly one line (CI checks it): `yes`, the sources given in the paper are to be
corrected, and the loop starts `revise`; `no`; or `owner`, he decides (a main result is known, or the
paper has `human_authors`). The last line is added by `revise`, in the pull request that corrects the
paper (AGENTS.md §5.6).

## Relations: `relations.toml`

```toml
[[relation]]
kind = "subsumes"     # subsumes, contradiction, duplicate, same-object
from = "Incognita.P003.upper_bound"
to = "Incognita.P001.upper_bound"
lean = "Incognita.BatchedBandits.Relations.p001_upper_bound_of_p003_upper_bound"
justification = "same constants and order; P003 assumes less"
date = "2026-11-25"
by = "claude-opus-5-5"
```

`subsumes` requires a Lean proof and quantitative content at least as good (same constants, same
order, hypotheses no stronger). A `contradiction` means a definition is wrong: it is also reported to
the owner.

## Gardening log: `garden.md`

A table, one row per item examined, newest last; rows are never edited or deleted (CI checks that
the file only grows: `scripts/certify.py check --base`):

```
| Date | Model | Item | Check | Outcome | Main |
|---|---|---|---|---|---|
| 2026-11-25 | claude-opus-5-5 | P001 thm:main | implication | implied by P003 thm:main (relation recorded) | 3f2a9c1e0b7d |
| 2026-11-26 | claude-sonnet-5 | P001 thm:main | back-translation | confirmed: the Lean says exactly the paper's statement | 3f2a9c1e0b7d |
```

- `Item`: a paper prefix and labels, or the paper alone (`P001`, `P001 (50 frozen statements)`): only
  the second form says that the **whole paper** was checked, which level 3 needs. A `back-translation`
  of the whole paper gives the number of statements read: CI refuses it unless it is the number of the
  frozen statements that count (not superseded) at `Main`. After such a row,
  checking what changed since is enough: `P001 (since 3f2a9c1e0b7d)`, with the `Main` of the last row of the
  whole paper for the same check, below the last row `reset`. No other parenthesis is read (CI refuses it). The labels
  of a confirmed `back-translation` come alone (`P001 thm:main, def:grid`): any other word is refused, since it may
  say that a part was not read.
- `Check`: `back-translation`, `double-formalisation`, `known-cases`, `coverage`, `numerical` (the
  **re-checks**, AGENTS.md §8), or `implication`, `contradiction`, `duplicate`, `same-object`,
  `directions`. One more, `reset`, is the owner's: `| <date> | owner | all papers | reset | <why> | <commit> |`
  says that the checks changed (CI accepts it only with a change of `scripts/certify.py`).
- `Outcome`: for a re-check, `confirmed` or `failed` first (alone, or followed by `:` and the
  details, as above), then the details; a failed re-check comes
  with an erratum or a statement correction of the paper, named in the row (`failed: … (E2)`). A `coverage` that finds a claim without a
  frozen statement is `incomplete: SC<n>`; a number too long to recompute is `not checked: <why>`,
  on a row of its own, and the whole paper is not confirmed until it is checked.
- `Main`: the commit of `main` the pass started from (`origin/main` in task.md).

`scripts/certify.py` reads the re-checks: a paper whose text changed since the Lean was checked is back at level 2
once a `back-translation` that names what changed is confirmed (AGENTS.md §9). A paper reaches level 3 when its last `back-translation`,
`coverage` and `numerical` rows on the whole paper are confirmed, for the current `paper.tex` and (the
first two) the current frozen statements, and its counter counts the confirmed re-checks of the current `paper.tex`, one per check type and model
(both ignore what was confirmed before the last row `reset`, which the owner adds when the checks change); if a
re-check failed, the paper is disputed (level 0) and caps its dependants until a later one confirms the
same item or the whole paper (any Lean re-check for a Lean re-check, the same check for `coverage` and `numerical`).
