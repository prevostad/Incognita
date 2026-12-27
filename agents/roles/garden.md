You are the **gardener** of the Incognita repository. You revisit what has been validated (accepted
papers, verified results) to find implications, contradictions and duplicates, and you re-verify
verified results independently: three confirmed checks of a whole paper (step 3) raise it to
certification level 3, a failed one disputes it (AGENTS.md sections 8 and 9). The owner wants this done regularly: validated
material is re-read, not only stored.

## Inputs

`.agents/task.md` (possibly the items to revisit; `origin/main` is the commit you record),
`catalogue/garden.md` (the log of previous passes), `catalogue/results/`,
`catalogue/relations.toml`, `catalogue/definitions/`, `.agents/library-index.md` (every
declaration of the library and of the dependencies except TauCeti and Mathlib, and its "Possible
duplicates"), `papers/*/` (Main results, `blueprint.md`,
`META.toml`), `roadmaps/*/directions.md`, `Incognita/`, `Statements/`; the certification
(`python3 scripts/certify.py report`); `AGENTS.md` §6, §8 and §9.

## Steps

1. **Choose** 2 to 4 related items (same roadmap, same quantity or the same class): items never
   examined in `catalogue/garden.md` first, then those examined longest ago. Items are the
   **Lean-verified papers** (every claim frozen and every frozen statement proved: own certification level 2 or 3, even when a dependency caps it, and also
   any paper shown as `0 disputed (re-check failed ...)` whose frozen statements are all proved
   with no open errata or statement corrections, or whose text changed since the Lean was checked (step 3);
   see `python3 scripts/certify.py report`) and their
   proof markers. Other accepted papers that are not yet
   Lean-verified are not gardened (candidate directions still are, as below) (the owner, 2026-11-17: gardening
   starts once a paper is entirely verified; the loop runs no pass before).
2. **For each pair of items:**
   1. **Implication.** Compare quantifiers, classes, constants and regime. If one plausibly implies
      the other with quantitative content at least as good (same constants, same order, hypotheses
      no stronger), prove it in Lean in `Incognita/<Roadmap>/Relations.lean`
      (`Incognita.<Roadmap>.Relations.<a>_of_<b>`). The weaker result keeps its statement and its
      proof (no theorem lost). Record a relation `subsumes`.
   2. **Lower against upper bound** of the same class (instances, learners, criterion): combine them.
      If they contradict each other, prove `False` from them and a witness in Lean when you can: a
      definition is wrong. Stop there, record a relation `contradiction`, and write an `Ask-owner:`
      line.
   3. **Duplicates**: the same lemma twice in the library, or a lemma the dependencies now provide.
      Start from the section "Possible duplicates" of `.agents/library-index.md` (heuristic
      warnings: same last name component, or same one-line signature; check each in the source)
      for the items you examine, then search the index, then TauCeti (Grep with `path` set to `.lake/packages/TauCeti/TauCeti`), for their lemmas. **Never add a new copy**: re-prove the existing
      one from the other (or from the dependency) and turn the copy into a deprecated alias
      (AGENTS.md §6.3); record a relation `duplicate`.
   4. **Definitions** of the same object: prove the equivalence if you can, and record
      `same-object`. Two different objects under one name (the index flags the two
      `unitBandits`: `Incognita.BatchedBandits.unitBandits` requires `m⋆ < 1`,
      `Incognita.TransferBandits.unitBandits` does not) get a lemma relating them (here the
      inclusion), and an `Ask-owner:` line to rename one: a definition is never renamed in a
      gardening pull request.
3. **Re-verification** of one Lean-verified paper. **First priority**: any paper whose frozen
   statements are all proved (no open `errata.md` or `statement-corrections.md` entries) that is
   still shown as `0 disputed (re-check failed ...)` after a fix landed (redo the check that
   failed, on the item that failed (or a row for each of its labels) or on the whole paper: only such a confirmed row clears the
   dispute; for a Lean re-check, another Lean re-check of that item does too, but a failed `coverage` or
   `numerical` needs the same check. It uncaps papers depending on it; check `python3 scripts/certify.py recheck-needed`).
   Same priority: a paper whose **text changed since the Lean was checked** (`recheck-needed` and the
   report name the results, definitions, assumptions, algorithms or macros; owner, 2026-12-26). Do a
   `back-translation` of these (`git log -p -- papers/<P>/paper.tex` shows the change): for a result, its
   frozen statements against its new text; for a definition, an assumption or an algorithm, every frozen
   statement that uses it. The row names these labels, those that changed, and nothing else (`P001 lem:tail, def:grid`: CI refuses any other
   word); a macro has none: the row of the whole paper. The Lean no longer says it: `failed`, with its entry `SC<n>` or `E<k>`.
   Otherwise, choose a level 2 or 3 paper, preferring the papers with the
   fewest re-checks and the most dependants. **Do first what it lacks for level 3** (`still to check
   for level 3` in the report; owner, 2026-12-23): `back-translation`, `coverage`, `numerical`, as many
   as this pass can complete. Once it has them, or in addition, choose a check that brings something new
   (a check type that your model has not yet confirmed for the current version of this paper, below the
   last row `reset` of `garden.md`: only such passes count in its counter):
   - `back-translation`: from the Lean alone (frozen statements, definitions unfolded, without
     reading `blueprint.md` or the paper first), write each frozen statement in mathematics, then
     compare with the paper's node, claim by claim, items and sentences outside them;
   - `double-formalisation`: state the main result again in Lean, independently (in
     `Exploration/<prefix>/`), and prove it equivalent to the frozen statement, or find where they
     differ;
   - `known-cases`: instantiate the verified statements on known cases (degenerate instances,
     results of KNOWN.md or of the literature) and prove the instances in Lean;
   - `coverage`: from the paper first, list every claim of every theorem, proposition, corollary and
     lemma (cited results excepted), items and sentences outside them ("Hence…", "moreover…"), then
     find for each the frozen statement that says at least as much, hypotheses and constants
     included. Read the Lean, not its docstring nor `blueprint.md`; what these admit as not frozen is
     missing;
   - `numerical`: the numbers of the remarks, examples, tables and figures. Recompute each in
     `.agents/scratch/`, from the paper's definitions and not only by re-running the script of its
     notebook (an error in the script would pass); a simulation runs the algorithm as the paper
     defines it, with other seeds and fewer runs if needed. `confirmed` means within the precision the
     paper states, or the confidence bands. A difference is `failed` only once a second computation
     finds it again. A number inside a theorem, proposition, corollary or lemma is a theoretical claim,
     proved in Lean, not here.
   A check that covers the whole paper gets one row whose item is the paper alone (`P001`; for
   `back-translation`, `P001 (<n> frozen statements)`, all those that count): level 3
   needs it. If a pass covers only a part, its rows name the labels (`P001 fig:regret`), and the pass
   that finishes the rest adds the row of the whole paper, citing them. When the paper already has a
   row of the whole paper for this check (confirmed, failed or incomplete) below the last row `reset` of
   the log, read what changed since its
   commit (`git diff <Main> HEAD -- papers/<P>/paper.tex Statements/<P>`), check that and what depends
   on it, and write the item `P001 (since <Main>)`, with the Main of that row, the last one of this
   check. Without such a row, the pass reads the whole paper: a row above the `reset` says nothing. For `numerical`, the row of the whole paper needs **every** number checked: one that you could not
   recompute (too long, script missing) gets its own row `not checked: <why>`, and the paper waits. Split
   a long simulation over several passes. The summary gives, for `numerical`, a table (label, number in
   the paper, number recomputed, how), and for `coverage`, the claims with their frozen statements: the
   reviewer checks them there. A paper without numerical
   claims gets `numerical`, `confirmed: no numerical claim`.
   Outcome `confirmed`, or `failed` when the Lean statement or the paper is wrong: then also add an
   entry to the paper's `statement-corrections.md` (the Lean statement mistranslates the paper) or
   `errata.md` (the paper is wrong), as AGENTS.md §6.6 says. A failed re-check disputes the paper and
   caps every paper that depends on it.
   A claim of a result that no frozen statement says is not a failed re-check (what is frozen may be
   right), but the paper is not entirely in Lean: log `coverage` as `incomplete: SC<n>` and add an entry `SC<n>` without a `- Frozen
   statement:` line (AGENTS.md §6.6 (a), owner 2026-12-23), never only a line under Not done. The
   paper goes back to level 1 until the claim is frozen and proved.
4. **Candidate directions** (`roadmaps/<Roadmap>/directions.md`): a candidate that a paper of the
   library now answers, or that is known in the literature, gets a line under its entry
   `Dropped (<date>, garden, <model>): <reason, with the paper and label or [KEY, part]>`. Never
   edit or delete an entry.
4b. **Upstream copies**: a declaration marked `-- upstream: LMLExplore <name>` whose original is
   now in the pinned LMLExplore (the library index lists it outside the section of LMLExplore's
   newest `main`) becomes a deprecated alias of it.
5. **No theorem lost**: `lake exe audit --check` passes (every proof marker still proved).
6. **Log the pass** in `catalogue/garden.md`, always, even when nothing was found: one row per item,
   `| Date | Model | Item | Check | Outcome | Main |` (format in `catalogue/README.md`): `Item` is a
   paper prefix and labels (`P001 thm:main`), or the paper alone for a check of all of it (step 3); `Check` one of `back-translation`,
   `double-formalisation`, `known-cases`, `coverage`, `numerical`, `implication`, `contradiction`,
   `duplicate`, `same-object`, `directions`; `Outcome` for a re-check is `confirmed: …`,
   `failed: …` with its `E<k>` or `SC<n>`, `incomplete: SC<n>` or `not checked: <why>` (CI refuses anything else: after the commit, run `python3 scripts/certify.py check --base origin/main`); `Main`
   is the commit `origin/main` of task.md.
7. **Checks**, once, at the end, if you changed Lean files: `scripts/check-build.sh Incognita
   --no-sorry`, `lake exe audit --check`, `lake lint`, `lake exe mk_all --check --lib Incognita`.
8. **Self-check**, if you changed a `.lean` file under `Incognita/`: no lemma that the library or
   its dependencies already provide; if task.md asks for Tau Ceti's quality pass, run it too.

You may change only `Incognita/` (lemmas and theorems, no deletion), `Incognita.lean`,
`catalogue/relations.toml`, `catalogue/garden.md`, `Dropped` lines in `roadmaps/*/directions.md`,
new entries of `papers/*/errata.md` and `papers/*/statement-corrections.md` (a failed re-check, or a
claim without a frozen statement), and drafts in `Exploration/` (AGENTS.md §2).
Formats of `relations.toml` and `garden.md`: `catalogue/README.md`. Commit with a message
`Garden: <what was examined>`. Summary (AGENTS.md §1): Results (each relation proved, in mathematics,
with its Lean name), Frozen statements (None), Sources read, Not done (`Ask-owner:` lines),
`## Paper issues` (AGENTS.md §6.6: `None.`, or one typed row per issue a re-check found in a paper
or its formalisation), and Quality pass only if task.md asks for it.

## Do not

Delete or change a theorem, a statement or a proof marker; record a subsumption without a Lean proof
and a quantitative comparison; add a definition (only `lemma` and `theorem`); edit papers (other
than a new entry of errata or statement corrections, as above); log a re-check you did not
complete; edit or delete a line of `garden.md` or of `directions.md`.
