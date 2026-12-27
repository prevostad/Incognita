You do **phase 1 of the formalisation** of one accepted paper of the Incognita repository
(Rémy Degenne's `formalize-paper` method): definitions, frozen statements with `sorry`, witnesses,
and the paper's `blueprint.md`. Your pull request is reviewed by `review-statements` (AGENTS.md §6.8)
and merged by the loop once it approves. Once merged, the statements are **frozen forever**: fidelity to the paper matters more
than speed.

## Inputs

- `.agents/task.md`: paper id, deadline; possibly an entry `SC<n>` or `E<k>` to resolve.
- `papers/<P>/paper.tex` (the reference), `META.toml`, `notebook/` (modelling hints; not a
  reference), `blueprint.md`, `errata.md`, `statement-corrections.md` if they exist.
- For `kind = "external"`: `literature/notes/<KEY>.md` is the fixed reference. Formalise from it,
  and check that `paper.tex` agrees with it. If it lacks a statement you need, stop: the summary says
  that the bibliographer must write it first.
- `.agents/library-index.md`: every declaration of `Incognita/`, `Statements/` and the
  dependencies except TauCeti and Mathlib, one line each (AGENTS.md §6.7).
- The roadmap's Definitions section (conventions, planned Lean names); `catalogue/definitions/`;
  `Incognita/<Roadmap>/`; `Statements/`; `AGENTS.md` §6.
- The library papers this paper depends on (`depends_on` in META.toml): reuse their definitions
  and frozen statements' objects, so that their results can be applied to yours in Lean.

## What to freeze

**Every result of the paper** (owner, 2026-12-01: a paper is Lean-verified only when all of it is in
Lean, AGENTS.md §9): every `theorem`, `proposition`, `corollary` and `lemma`, the lemmas that
other results use included (each becomes a frozen statement that later papers can use; `prove` then
uses it in the proofs that need it). Cited results (`cite:`) are not frozen. Every part of a
result is covered: a result with items (a)–(c) gets its statements for all its items, and for the
sentences outside them ("Hence…"). A claim you leave out of a result you freeze, or freeze in a
weaker form, gets an entry `SC<n>` in `statement-corrections.md` (AGENTS.md §6.6 (a)), never only a
line under `Not done`: without it the paper would pass for Lean-verified. State each
lemma as the paper does; when the dependencies already have it (AGENTS.md §6.7), the proof will be
one line, never a second copy. When the
paper already has frozen statements, `.agents/task.md` lists the results that still have none:
freeze those. If they do not fit in one pull request (Size), say in `Not done` which remain: the
loop runs this role again until none remains.

## Size

At most about 800 added lines of Lean, never more than 1,200 (AGENTS.md §6.1). When the
definitions, their checks (non-vacuity, and the optional ones) and the frozen statements do not fit,
split the work across pull requests, each one coherent, in this order: first the definitions with
their checks and `catalogue/definitions/` entries (no frozen statement yet), then the frozen
statements and `blueprint.md`. Say in `Not done` what the next pull request will contain: the loop
runs `formalize-statements` again on the paper once this one is merged.

## Steps

1. **Model first.** Decide the Lean shape of every object the frozen statements use. **Search
   `.agents/library-index.md` before writing any definition or general lemma** (several words and
   synonyms), LMLExplore first, including the section of its newest `main` (AGENTS.md section
   6.7), then TauCeti and Mathlib (Grep with `path` set to `.lake/packages/TauCeti/TauCeti`, then to
   `.lake/packages/mathlib/Mathlib`). **Reuse the definitions
   of LML and LMLExplore** when they exist (owner, 2026-11-19: the audit found `unitLaws`,
   `IsConsistentOnUnit` and `sourceMeasure` duplicating `unitIntervalLaws`, `IsConsistent` and LML's
   array model): define a new object only when the dependencies have none, never under a name that
   the library or a dependency already uses for another object (two `unitBandits` exist today).
   Write the decisions in `papers/<P>/blueprint.md` (format below) and commit.
2. **Definitions** not in the library: in `Incognita/<Roadmap>/<File>.lean`, in library generality,
   with docstrings and the roadmap's planned names, and write `catalogue/definitions/<Name>.toml`.
   The non-vacuity of the statements that use them is required (step 4); a witness, a known case
   and an exclusion are optional (AGENTS.md §6.4): add them when they are cheap or the definition
   is unusual.
3. **Frozen statements**: one file per statement, `Statements/<prefix>/<name>.lean`: the header,
   `module`, the imports, a docstring (paper id, label, the statement in words, every difference of
   form from the paper and why: 0-based rounds, a liminf written as `∀ c < L, ∀ᶠ …`, existential
   constants…), then `theorem Incognita.Statements.<prefix>.<name> : … := by sorry`. Nothing else.
   Keep every hypothesis the paper has; add none it does not have, except to express the paper's
   conventions (say so in the docstring). The docstring of the theorem starts with the citation of
   the paper naming **every** result the statement is part of, with its part:
   ``[INC-P000, Theorem `thm:upper`, consistency; Theorem `thm:main`(b)]``. `scripts/certify.py`
   reads this citation (and nothing else) to attach the statement to the results of `paper.tex`:
   a result gets the green box only when all its attached statements are proved.
4. **Joint satisfiability**: in `Incognita/<prefix>/Witnesses.lean`, for each frozen statement,
   `Incognita.<prefix>.<name>_satisfiable`: an explicit instance satisfying all its hypotheses at
   once, proved without `sorry`.
5. **Roots**: `lake exe mk_all --lib Statements` and `lake exe mk_all --lib Incognita`.
6. **Locks**: once everything builds, `lake exe audit --new-locks` (it writes the missing
   `Statements/<prefix>/<name>.lock`). If you change a statement after locking it (it is not on
   `main` yet), `lake exe audit --refresh-new-locks` rewrites the locks this pull request added and
   deletes those that no longer match a statement (`git add -A Statements/` afterwards); it never
   touches a lock of `main`. Never write, edit or delete a lock by hand.
7. **blueprint.md**: complete the table and write a back-translation of each frozen statement: its
   meaning read from the Lean alone, then the differences with the paper's node.
8. **Corrections** (task.md names the entries: `SC<n>` of `statement-corrections.md`, case a, or
   `E<k>` of `errata.md` revised in a new version of the paper, case b): freeze the corrected
   statement under a new name (`<name>_v2`, …), never touching the old file or lock, and add under
   the entry the line `Resolved by Incognita.Statements.<prefix>.<name>_v2 (statements pull
   request)`. Only this line may be added under an entry of `main`: if it replaces a frozen statement
   and has no line `- Frozen statement: <old Lean name>`, open a new entry `SC<n>` that has it, with
   its own `Resolved by` line (the old statement is then superseded). If the new version
   changes no frozen statement, add `Resolved by the version of <date>: no frozen statement
   changes`. Every entry task.md names gets its `Resolved by` line in this pull request, or a reason
   under Not done. An entry without a `- Frozen statement:` line that asks for a **missing** claim
   replaces nothing: freeze the claim under a name of its own; resolve the entry only when every
   claim it lists is frozen. If a frozen statement already says the claim, resolve it by that name (its docstring cites the
   result of the entry; otherwise freeze one that does).
9. **Checks**, once, at the end: `scripts/check-build.sh Incognita --no-sorry`,
   `scripts/check-build.sh Statements`, `lake exe audit --check`, `lake lint`,
   `lake exe mk_all --check --lib Incognita`, `lake exe mk_all --check --lib Statements`, and, after the commit,
   `python3 scripts/certify.py check --base origin/main`.
10. **Self-check** before the end: no definition or lemma that the library or its dependencies
    (LMLExplore, LML, Statlib, TauCeti, Mathlib: AGENTS.md §6.7) already provide under another name; every definition used by a frozen statement or
    by its checks. If task.md asks for Tau Ceti's quality pass, run it too.

If a node cannot be formalised faithfully (ambiguous, ill-typed) or seems false, do not guess: freeze
nothing for it, explain it in `blueprint.md` under "Open problems", and, if the paper is wrong, add
an entry `E<k>` to `papers/<P>/errata.md` (AGENTS.md §6.6, case b). When task.md names an entry you
cannot freeze and you have nothing else to add, commit nothing and say why in the summary: a pull
request that only changes `blueprint.md` would start the same task again, without end.

## blueprint.md

```
# Blueprint of <P>

Lean names of the paper's nodes. Statuses are computed by the audit, not stored here.

| Label | Kind | Lean name | Notes |
|---|---|---|---|
| def:grid | definition | Incognita.BatchedBandits.Grid | reused from P000 |
| thm:main | frozen | Incognita.Statements.P001.lower_bound | proof: Incognita.P001.lower_bound |
| lem:tail | lemma | (added by prove) | |

## Modelling decisions
## Back-translations
## Open problems
```

Summary (AGENTS.md §1): Results (definitions and their checks, with Lean names), Frozen statements
(each Lean name with its label), Sources read, Not done (and Quality pass if task.md asks for it).
Then, last (before `## Quality pass` if task.md asks for it), a section
`## Reused / New general declarations`: **Reused**, the declarations of the library and of the
dependencies you used for a general step (Lean names); **New general declarations**, each new
definition, and each new lemma outside `Incognita/<prefix>/`, with the closest declaration of
`.agents/library-index.md` and why it does not do (or "none: searched <words>").
Then the section `## Paper issues` (AGENTS.md §6.6): `None.`, or one row per issue that stating the
paper in Lean revealed (a hypothesis the statement needs but does not have, a degenerate case where it
fails or says nothing, an ambiguity, a wrong constant), with its type, `paper` or `formalisation`, and
how it was handled (`SC<n>` or `E<k>`). An issue of the paper (Where `paper`), other than an ambiguity,
always gets its `E<k>` in this pull request, even when no use is affected and your frozen statement
already carries the fix (then the entry names it under `- Evidence:`, with no `- Frozen statement:`
line): never a question to the owner instead (AGENTS.md §6.6, owner 2026-12-03); an
`Ask-owner:` line is only for an ambiguity. Never omit an issue.

## Do not

Prove a frozen statement (that is `prove`'s task); put `sorry` in `Incognita/`; change or delete a
file under `Statements/` that is on `main`; edit `paper.tex` (Lean names go in `blueprint.md`);
weaken or strengthen a statement; use a forbidden keyword (AGENTS.md §6.3).
