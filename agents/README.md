# Running agents (operations)

**Status: v3, written and tested without Claude** (offline tests, sandbox tests on the server, dry
runs against GitHub); no real night has run on it yet.

Each agent task is one non-interactive Claude Code session (`claude -p`) with one role. The role
prompts are in [roles/](roles/) (`agents/roles/<role>.md`, read from `main`); [AGENTS.md](../AGENTS.md)
is the contract they all follow. This file is the operations part: how a task runs, the loop, the
settings, the setup and the launch.

| Role | Call (`scripts/agent.sh …`) | Writes | Model | Timeout |
|---|---|---|---|---|
| `write-paper` | `write-paper <Roadmap>` | a new `papers/P<nnn>-<slug>/` (number given in task.md): `paper.tex`, `DOSSIER.md`, `refs.bib`, `META.toml`, `notebook/`; `literature/` | author | 90 min |
| `draft-judge` | `draft-judge <PR>` (a new paper's draft in its research phase, AGENTS.md §3) | report (comment `draft-judge`, first line `Verdict: <n>/10`); no status | author | 60 min |
| `referee-scope` | `referee-scope <PR>` (reads the reader build) | report (comment) + status `Referee scope` | reviewer | 60 min |
| `referee-proofs` | `referee-proofs <PR>` (reads the blueprint build) | report (comment) + status `Referee proofs` | reviewer | 60 min |
| `revise` | `revise <PR>` (revision or repair of a paper PR, an owner's presentation revision included) or `revise <Paper>` (disputed, a source correction, or a dependency check) | its paper's `paper.tex`, `DOSSIER.md`, `refs.bib`, `META.toml`, `notebook/`, `errata.md`, `dependency-checks.md`, the `Corrected in version` line of its attribution audit; `literature/` | author | 90 min |
| `formalize-statements` | `formalize-statements <Paper>` | `Statements/P<nnn>/` (`.lean`, `.lock`; additions), `Statements.lean` (imports), `Incognita/`, `catalogue/definitions/`, the paper's `blueprint.md`, `errata.md`, `statement-corrections.md` | author | 90 min |
| `review-statements` | `review-statements <PR>` | report + status `Incognita review` | reviewer | 30 min |
| `prove` | `prove <Paper>` | `Incognita/`, `catalogue/results/P<nnn>-<name>.toml` (additions), the paper's `blueprint.md`, `formalisation.tex`, `errata.md`, `statement-corrections.md` | author | 90 min |
| `review-pr` | `review-pr <PR>` | report + status `Incognita review` | reviewer | 30 min |
| `fix-pr` | `fix-pr <PR>` or `fix-pr main` | the PR's branch, within the paths of the role that opened it; on main: `Incognita/`, `Incognita.lean`, `Statements.lean` (imports) | author | 90 min |
| `bibliographer` | `bibliographer <Paper>` (a paper that waits for its source notes or its attribution audit) or `bibliographer -` | `literature/`, `catalogue/attribution/`, papers' `refs.bib` | author | 90 min |
| `garden` | `garden` | `Incognita/` (theorems), `catalogue/relations.toml`, `catalogue/garden.md` (rows appended); `Dropped` lines under existing entries of `roadmaps/*/directions.md`; entries of `papers/*/errata.md`, `statement-corrections.md` after a failed re-check or for a claim without a frozen statement | author | 90 min |
| `propose-roadmap` | `propose-roadmap <Roadmap>` (no free item left) or `propose-roadmap -` (periodic) | one new `roadmaps/<Name>/ROADMAP.md` + `KNOWN.md`, or one new `roadmaps/<Roadmap>/extensions/X<k>.md` (status `proposed`); `literature/` | author | 90 min |
| `review-roadmap` | `review-roadmap <PR>` | report + status `Incognita review` | reviewer | 30 min |
| `rubric-<name>` | `rubric-<name> <PR>` (a Lean PR; `<name>` one of Tau Ceti's 11 rubrics, [rubrics/](rubrics/README.md)) | report + status `Incognita rubric/<name>` | reviewer | 60 min |

**Lean pull requests** (role `prove` or `formalize-statements`, or any other PR whose diff changes
a `.lean` file under `Incognita/` or `Statements/`; `is_lean_pr` in `scripts/lib.sh`) are reviewed
like LMLExplore's (owner, 2026-11-17; AGENTS.md §6.8): after their Incognita review (`review-pr` or
`review-statements`), the rubrics of `INCOGNITA_RUBRICS`, one session each, in Tau Ceti's order
(`correctness`, `reuse`, `scope`, `attribution`, `api-design`, `generality`, `placement`, `naming`,
`documentation`, `proof-quality`, `quality-pass`), on the same head. Their prompt is Tau Ceti's,
from `main` ([rubrics/README.md](rubrics/README.md): `tauceti/_common.md`, Incognita's
`_incognita.md`, the pull request, the rubric); their tools are read-only. A `request_changes` does
not stop the round (one fix round then answers every report); a `block` does (a fix round, then
`needs-human` after `INCOGNITA_BLOCK_LIMIT` blocked heads). Such a PR merges only when every rubric
approves its current head; the authors report Tau Ceti's quality pass in the description (section
`## Quality pass`, replaced by each fix round's).

This column is a summary of the table of [AGENTS.md](../AGENTS.md) §2, which `role_allows` in
`scripts/lib.sh` follows line for line (`scripts/test-lib.sh` tests each line). Every writing role
but the bibliographer may also change `Exploration/` and `Exploration.lean`; nothing under
`papers/` is ever deleted. Nobody may change: dot-files or directories, `CLAUDE*.md`, `AGENTS*.md`, `GEMINI*.md`,
`README.md`, `CONTRIBUTING.md` anywhere, `LICENSE`, `lakefile.*`, `lean-toolchain`,
`lake-manifest.json`, `templates/`, `agents/`, `docs/`, `scripts/`, `tests/`, `roadmaps/` (except a
proposal of `propose-roadmap`, checked whole by `scripts/certify.py proposal`, and `Dropped` lines of
`garden`), `literature/notes/TEMPLATE.md`, `papers/*/withdrawn.md`, `papers/*/human-audits.md`, the
generated `papers/library.bib`, `papers/*/certification.tex` and `catalogue/certification.md`,
symbolic links, submodules, files over 1 MB, a secret (Claude, GitHub or Google token, private key), or a
frozen statement (anything but an addition under `Statements/`).

## How a task runs (isolation, DECISIONS D11–D13)

The loop runs as the user `lean` in its own clone of `main` (`~/Incognita`, never edited by hand).
Sessions run as the user **`incognita-agent`**, which has no GitHub token, no SSH key, no sudo and no
access to `/home/lean`; this isolation is a **hard requirement**: the sessions' tools run LaTeX
(`latexmk`, `pdflatex`), Python (`python3`, numerical experiments) and Lean code written by the agents,
and `scripts/agent.sh` refuses to start without it.

1. **Inputs.** `scripts/agent.sh` fixes the head `H` of the PR (if any) when the task starts, writes the
   context files and a git bundle (main + `H`) in `/srv/incognita/in/<task>/`, and copies
   `scripts/agent-side.sh` there (so the agent cannot change it).
2. **Preparation** (`prepare_agent_work` in `scripts/lib.sh`). First, no process of the agent may
   run (`agent_idle`): leftover units are stopped (`systemctl stop 'incognita-*'`), and if
   `pgrep -u incognita-agent` still finds one, the task is refused (exit 5, logged). The loop
   restores the agent's `~/work/.lake` from its own (`rsync --delete`, as root, after checking that
   no directory was replaced by a link): nothing a session changed or planted there survives. Then,
   as `incognita-agent` in the sandbox (`agent-side.sh prepare`): the home keeps nothing of an
   earlier session but `~/work/.lake` and `~/.elan` (`CLAUDE.md`, `~/.claude*`, `~/.config` with
   `~/.config/git`, `~/.local` with the Python user site, shell files... are removed; `.bashrc`,
   `.profile`, `.bash_logout` come from `/etc/skel`, `~/.claude*` from `/srv/incognita/template`).
   The clone is **rebuilt from scratch**: everything in `~/work` but `.lake` is removed, the old
   repository included (its configuration, index, hooks, replace refs, grafts, shallow file, a
   common directory elsewhere, `.git` files in subdirectories...); then `git init` (no template),
   a fixed configuration, no global or system configuration (`GIT_CONFIG_GLOBAL=/dev/null`…,
   `GIT_NO_REPLACE_OBJECTS=1`, no hooks, attributes or file system monitor: no filter can run), a
   fetch of the bundle (`origin/main`, `origin/pr-head`) and a checkout of the branch
   `incognita-task` (at `main`, or at `H` for PR tasks): the working tree is exactly that commit
   (checked: every index entry plain, no skip-worktree or assume-unchanged, nothing untracked). In
   `.lake`, every `CLAUDE*.md`, `AGENTS*.md`, `GEMINI*.md` and `.claude/` is removed (those tracked by a dependency
   are hidden from the dependency's git with `skip-worktree`, set by the preparation on the index
   the restore just brought back, so that lake does not report local changes), and the context
   files are copied to `.agents/`. If the preparation fails, the agent's home is **repaired once**
   (`repair_agent_work`: as root, with no process of the agent running, everything but `~/.elan`
   and `~/work/.lake` is removed) and the whole preparation runs again; if it still fails,
   `agent.sh` exits 7 and the night stops (the report says why). The session's timeout is what is
   left of the time announced in task.md.
3. **Session**: `sudo systemd-run --quiet --wait --pipe --collect --uid=incognita-agent …
   -p EnvironmentFile=/etc/incognita/agent.env -p RuntimeMaxSec=<timeout> -p MemoryMax=6G
   -p NoNewPrivileges=yes -p PrivateTmp=yes -p ProtectSystem=strict -p ProtectProc=invisible
   -p PrivateIPC=yes -p PrivateDevices=yes -p TemporaryFileSystem=/dev/shm:mode=1777
   -p TemporaryFileSystem=/run/lock:mode=1777
   -p ReadWritePaths=/home/incognita-agent -p ReadOnlyPaths=/home/incognita-agent/.elan
   -p InaccessiblePaths=/home/lean -E PATH=/opt/incognita/bin:~/.elan/bin:… -E PYTHONNOUSERSITE=1
   /opt/incognita/bin/claude -p --output-format json --model … --effort … --max-turns …
   --permission-mode acceptEdits --allowedTools …`, the prompt (role file + a pointer to
   `.agents/task.md`) on stdin. Claude Code is a root-owned copy outside the agent's home, and the
   toolchain is read-only: no session can change them for the next one (lake works with `~/.elan`
   read-only; toolchains are installed only by the loop, `sync_agent_lake`). A session sees no
   process of another user, and nothing it leaves outside its home reaches the next session: `/tmp`,
   `/var/tmp`, `/dev/shm`, `/run/lock` and IPC objects are private to the unit. The JSON result is
   read from the pipe (first 8 MB; stderr: first 2 MB).
4. **Outputs**, as `incognita-agent` in the same sandbox with `/srv/incognita/out/<task>` writable
   (`agent-side.sh collect`): the clone's `.git/config` rewritten again, no global or system git
   configuration (`GIT_CONFIG_GLOBAL=/dev/null`…), no hooks, attributes or file system monitor,
   and only plumbing that runs no filter (`rev-parse`, `rev-list`, `bundle`; never `git status`):
   a git bundle of the new commits (not in `main` nor in `H`), and the first 200 000 bytes of
   `.agents/summary.md` (a regular file). The loop never runs git or lake in the agent's clone and
   **never opens a file of the output directory as itself**: it reads each one as the agent user
   (`sudo -u incognita-agent head -c`, after `test -f` and `! test -L`: a regular file, not a link
   nor a FIFO; `out_read` in `scripts/lib.sh`; any entry there that is not a regular file makes it
   keep nothing: `out_irregular`), copies the bundle the same way (at most
   `INCOGNITA_BUNDLE_MAX` bytes), fetches it into its own clone (`transfer.fsckObjects`), checks
   the whitelist on `git diff --raw -z --no-renames`, and pushes with its own token. Uncommitted
   work is dropped.
5. **Publication.** The session's commits are **squashed into one commit** (`git commit-tree` with
   the tree of the agent's head; author and committer the bot identity `Incognita agents
   (prevostad) <prevostad@users.noreply.github.com>`, the model and the role in the trailers
   `Incognita-Model` and `Incognita-Agent-Role`): on the PR head `H` for a round on a pull request
   (on its base when the round rebased the branch), on the merge base with `main` for a new pull
   request; what an intermediate commit added and a later one removed is never pushed. Writing
   roles: a new PR (branch `agent/<role>-<stamp>`, first line of the body
   ``Role: `<role>`. Target: `<target>`. Model: `<model>`.``, then the summary), or a push to the PR
   branch with `--force-with-lease` against `H` (`fix-pr`, `revise`) and a comment. A writing session
   that fails (timeout, `error_max_turns`…) with commits gives a **draft PR labelled `incomplete`**,
   continued later by `revise` (a paper PR) or `fix-pr` (any other). A `write-paper` session that
   ends normally gives a **draft PR labelled `research`** (AGENTS.md §3): `draft-judge` rates it
   (again after each new result), `revise` continues it (a research round), and the loop marks it ready for the referees
   (`submit_draft`, comment `draft-submitted`) when `draft_state` (`scripts/lib.sh`) says so. Reviewers: the report (the file `.agents/report.md` of the session, read only when it ended
   normally; its first line is the verdict, AGENTS.md 5.4) is posted as a comment whose first line is the
   hidden marker `<!-- incognita:<role>:<H> -->`, then the commit statuses are set on `H` with the
   description `role=<r> verdict=<v> pr=<n>`: `Incognita review` (review-pr, review-statements), or
   `Referee scope`, `Referee proofs` and the aggregate `Incognita review` (success only when both
   referees accept the same head); a rubric sets `Incognita rubric/<name>` (`role=rubric-<name>
   verdict=approve|request_changes|block`; success only for `approve`). A fix round on a Lean PR
   whose summary has a section `## Quality pass` replaces that section of the PR's description
   (`replace_section`). Lines `Ask-owner: …` of a report or of a writer's summary (even
   without a commit) go to the pinned issue "Questions for the owner".
6. **Sanitising.** Every agent text posted to GitHub: control and bidi characters removed, anything
   like a secret redacted (a Claude token `sk-ant-…`, a GitHub token `gh[pousr]_…` or
   `github_pat_…`, a Google key or OAuth token, a private key block), `<!--` escaped, `@` followed by a zero-width space,
   closing keywords (`fixes #3`) neutralised, truncated at 60 000 characters. A diff containing
   such a secret is refused. A comment whose POST failed is posted again only if no identical one
   exists (a timeout may have posted it).

Context files in `.agents/` (listed in `task.md`; AGENTS.md §1 describes them to the agents):
`task.md` (role, target, PR and head, paper and its Lean prefix, or for `write-paper` the number of the
new paper, roadmap and KNOWN.md paths, deadline, situation — e.g. the errata entries to resolve, or
for `write-paper` the items it may take (`certify.py draw`) —,
output rules), `open-prs.md` (one line per open PR with its Role/Target line: busy targets), and
depending on the task `pr.diff` (`git diff $(merge-base main H) H`), `pr.txt` (title and body),
`reports.md` (earlier trusted reports on the PR; for `write-paper`, `draft-judge` and `referee-scope`, also the
referee reports of the roadmap's rejected papers; for `bibliographer <Paper>`, the scope reports on
the pull request that added the paper), `revision.diff` (for a reviewer: diff since its last
report; for a paper, its directory only), `owner-answers.md` (the owner's comments on the issue
"Questions for the owner", without the loop's marker, after the questions they follow), `ci-log.txt`
(end of the failed logs of the workflows CI and Papers), `papers.md`
(write-paper: papers and directions of the roadmap on main, in open PRs, rejected, set aside),
`known-private.md` (the owner's private KNOWN entries of the roadmap, from
`$INCOGNITA_PRIVATE_KNOWN/<Roadmap>.md`, only if that variable is set), `items.md` (write-paper,
propose-roadmap: the roadmap's items D, F, C and their state, `scripts/certify.py items`; for
write-paper, with the open, rejected and set-aside PRs, `--prs`),
`roadmaps.md` (propose-roadmap: every roadmap, its status, domain, KNOWN.md, extensions, free
items, and the existing domains), `quality-pass.md` (prove, formalize-statements, garden, fix-pr and
the rubric quality-pass: Tau Ceti's PR template, `agents/rubrics/tauceti/pull_request_template.md`
of main), `library-index.md` (formalize-statements, review-statements, prove, garden, and
review-pr on a Lean PR: the library index, below). The prompt is the role file (for a rubric: Tau Ceti's prompt, [rubrics/README.md](rubrics/README.md))
verbatim (no substitution), followed by a pointer to `task.md`. Writing roles write
`.agents/summary.md`.

**The library index** (`scripts/library-index.py`, owner request of 2026-11-25: papers should become
easier to formalise as the library grows, which needs a library that is read and reused). For the
roles above, agent.sh writes `.agents/library-index.md` from the loop's clone, without compiling and
without a checkout: `Incognita/` and `Statements/` at `main` (`--ref $M`, read with `git cat-file`;
reviewers compare a PR's new declarations with what `main` already has), and the packages
LMLExplore, LeanMachineLearning and Statlib of `$INCOGNITA_REPO/.lake/packages` (never TauCeti nor
Mathlib, too large: agents Grep them with `path` set to `.lake/packages/TauCeti/TauCeti` and
`.lake/packages/mathlib/Mathlib`; with TauCeti the index was 176 MB, always cut, and took 80 s). One
Markdown line per declaration, grouped by module: kind (`frozen` for a frozen statement, whose proof
is never read; `private`, `deprecated` marked), full name with its namespaces, a one-line signature
(truncated), the first sentence of the docstring, `file:line`; fields of structures and
constructors of inductives in braces. The parser is a heuristic over the source text (comments,
docstrings and strings masked; declarations at column 0; `namespace`, `section`, `mutual`, `end`
tracked; attributes and modifiers skipped): it does not see section `variable`s, `where`
auxiliaries, generated names (anonymous instances, projections, `to_additive`, `simps`). Size cap
`INCOGNITA_LIBRARY_INDEX_BYTES` (default 30 000 000 bytes, three times the index of 2026-12-26): signatures are shortened, then dropped
(packages first), then docstrings of package lemmas, and only then is the file cut (said in the
file and in the log). A section **Possible duplicates** (warnings only, never a CI failure) lists declarations of
`Incognita/` that share their last name component with a declaration of another module (generic
tails, the API of two different types `A.foo`/`B.foo`, and the proof of a frozen statement
excepted), or whose one-line statement is identical to another lemma's (witnesses `_satisfiable`
excepted); `garden` starts its duplicate checks from it (on main on 2026-11-25: the two
`unitBandits`, and `integrable_id_of_mem_unitLaws` proved twice). If the script fails, the session
runs without the file (a warning in the log). Test: `python3 scripts/test-library-index.py` (fixture
snippets, run by CI). By hand: `python3 scripts/library-index.py --repo . --out index.md` (working
tree), `--ref origin/main`, `--no-packages`.

Paper verdicts: `Verdict: accept|major|reject`, computed by the referee from its defect table
(`reject` if any F, `major` if any G or L, `accept` if only P: an accepted paper keeps no error;
`minor` is read as `major`); other reviews (`review-roadmap` included):
`Verdict: approve|request_changes|reject`; rubrics: `Verdict: approve|request_changes|block`. The runner
reads the first line of the report only (blank lines and a code fence before it skipped;
`report_verdict`): a `Verdict:` line further down, quoted from the pull request for example, is
never read. A verdict whose status GitHub refused even after retries is kept
(`state/pending-statuses/`) and set at the next pass, not reviewed again (`set_status_kept`). A pull
request is closed (rejected, set aside) before its comment and label are posted: a `rejected`
comment on the head of an open pull request means that the owner reopened it. A paper is rejected (PR closed with the label
`rejected`) on a `reject` (a roadmap proposal too), or on a `major` after `INCOGNITA_REVISION_ROUNDS` (4) revision rounds (only
`revise` rounds answering a referee's `major` count; repairs of a paper PR are fix rounds, comment
kind `revise-fix`, never limited: only referees reject a paper; owner, 2026-11-15); a non-paper PR gets `needs-human`
on a `reject` or after `INCOGNITA_FIX_LIMIT` fix rounds, and any PR (papers included) after
`INCOGNITA_REVIEW_FAIL_LIMIT` (3) reviews without a verdict and without a partial report, or
`INCOGNITA_REVIEW_PARTIAL_LIMIT` (4) review sessions stopped before their verdict (each posts its
report so far, `.agents/report.md`, as a comment `<role>-partial`, and the next session of the role
continues from it; a stopped session does not count among the night's failures). When the owner reopens a rejected PR
(and removes the label), its rounds are counted again from the reopening, and a referee's `reject`
on its head is answered by one more revision.

## The loop (`scripts/loop.sh`, SPEC §3, D5, D13–D15)

Pass after pass until the deadline (`INCOGNITA_DEADLINE`), never exiting on its own otherwise:

1. fetch `main`; list the open PRs (`--limit 200`; a failed `gh` call is "unknown": back off, never
   "empty"); agents' PRs = same repository, branch `agent/*`, opened by the loop's account (`OWNER =
   gh api user`), with a Role line; papers of the owner (branch `owner/*`, role `write-paper` for a
   new paper or `revise` for a presentation revision of an accepted one, AGENTS.md §5.6) are
   refereed, revised and merged like agents' paper PRs. Fork PRs are ignored everywhere.
2. `main` is red only if the push CI of its head failed after one automatic rerun: then no task, no
   review and no merge, except a `fix-pr main` task and the work on its PR (its repairs, its review,
   its merge): no build repair and no writing task start from a broken `main`.
3. **Merge** at most one PR per pass, via `PUT /pulls/N/merge` with `sha=H` and a commit message
   whose trailers (`Incognita-Role`, `Incognita-Reviews`, …) record the verdicts for
   `scripts/certify.py`: build green on `H` (the
   check "Build and check" of the workflow CI, and "Compile papers" of the workflow Papers for paper
   PRs or when it ran; `CI_JQ` in `scripts/lib.sh`); trusted
   statuses on `H` (created by OWNER, not by a workflow) accepting it; every changed path in an enabled
   category of `INCOGNITA_AUTOMERGE` (`papers` — both referees; `literature`; `proofs` — lemmas and
   theorems only, no `def`/`structure`/`instance`/`notation3`/`irreducible_def`/… even after a
   docstring, `@[…]` groups, `open … in` or `local`/`scoped` (`adds_only_theorems`); `exploration`;
   `directions`; `statements` — once `review-statements` approved, enabled by the owner on
   2026-11-17); `corrections` (`statement-corrections.md`, and `errata.md` in a statements PR: what
   supersedes a frozen statement) once `review-statements` approved it, which checks that the
   correction is justified and says whether it weakens the paper's claim (owner, 2026-11-25: no
   owner in the loop; the certification line lists every superseded statement); for a Lean PR, `approve` of
   every rubric of `INCOGNITA_RUBRICS` on `H` itself (a verdict on an older head is stale; the
   trailer `Incognita-Reviews` lists them, `rubrics=<name>:<verdict>,…`); the whitelist of the role checked again; for `.lean`/`.lock` changes,
   `main` an ancestor of `H`. Anything else waits for the owner (listed in the night report).
   A pull request that waits for the owner is still kept rebased (the check "Lean changes on top of
   `main`" comes first).
   **Candidate directions** (AGENTS.md §4.1): an accepted paper is merged as reviewed; then a job
   (`state/candidates/<P>`) makes the loop open a pull request of its own (role `loop`, branch
   `agent/loop-directions-<stamp>`, body ``Role: `loop`. Target: `<P>`.``): one scripted commit on
   top of `main` appending the open questions the scope referee rated as candidates (all its
   reports on the paper's pull request, the latest rating of each question winning;
   `scripts/certify.py add-candidates`) to `roadmaps/<R>/directions.md`, with the status
   `Incognita loop` (`role=loop verdict=directions`). It is never reviewed, repaired nor rebased by
   an agent: it merges (category `directions`) once CI is green and `certify.py verify-scripted`
   accepts it whole; a conflicting one is closed and made again on the new `main`; one whose CI
   fails waits for the owner (`needs-human`).
4. **Roadmap proposals** (AGENTS.md §4.2): for a proposal that `review-roadmap` approved, the loop
   posts a veto window (`veto-window` comment: `Window: <night> to <night + INCOGNITA_VETO_NIGHTS>`)
   inside an existing domain, or asks the owner (`owner-approval`) for a new domain. A comment of the
   owner (without the loop's marker) starting with `veto`, or the label `veto`, stops it; one
   starting with `approve` approves it at once (the latest wins; an `approve` counts only after the
   latest `review-roadmap` report and the last fix round). Once approved, a scripted commit
   (`certify.py approve-roadmap`, status `Incognita loop` with `verdict=approved`) sets the status
   line to `approved` with the dates, and the merge follows (category `roadmap`, only this way),
   unless the owner's latest word is then a `veto` (read again at merge time).
5. **Mechanical rebase** (no Claude) of conflicting agents' PRs, of ready Lean PRs behind main, and
   of PRs whose build failed on a head behind main (once per head, before any repair agent: the
   failure may come from the old base); a PR rebased in a pass gets no task until its new CI;
   conflicts on root import files are resolved by the sorted union of their import lines; any other
   conflict goes to `fix-pr`. Statuses are copied to the new head only if the pull request changes
   the same thing (`same_change`; the rubrics' statuses too): it adds and removes the same lines,
   file by file; main may change the rest of a file it touches, as any other file, and the CI of
   the rebased head judges the whole.
6. **One agent task**, the first available after the filters (target not busy in an open PR, fewer
   than `INCOGNITA_MAX_FAILS` failures tonight for this role and target, not parked, not waiting
   after sessions without a commit (`INCOGNITA_NOCOMMIT_AFTER`), enough time before the deadline),
   in the order of AGENTS.md §3: `fix-pr main` if main is red; repairs and
   revisions — `revise` for paper PRs (referees' `major`, failed build, failed rebase, incomplete
   draft, research round of a draft labelled `research`), `fix-pr` for the others (changes requested, failed build, failed rebase, incomplete draft;
   for a Lean PR, once every rubric judged the head, or at once after a rubric's `block`);
   reviews (`draft-judge` on a draft labelled `research` not judged since its last new result; `referee-scope`, then `referee-proofs`; `review-statements`; `review-pr`; then, for a
   Lean PR, the first rubric without a verdict on the head, `rubric-<name>`); every
   `INCOGNITA_ROTATION_EVERY` tasks a `garden` (only once a proof marker `catalogue/results/*.toml`
   exists) or `bibliographer` task (before it, a `garden` on the papers of `certify.py
   recheck-needed`); the corrections of accepted papers: `revise` of disputed papers
   (errata entries neither revised nor resolved), `formalize-statements` for the corrected
   statements (errata entries revised but not resolved, unresolved statement corrections), `revise`
   for dependency checks (`certify.py depchecks`: a dependency has a newer version than the one
   cited); `prove` (frozen statements still open and not superseded; the papers with the most
   dependants first, then the oldest: `certify.py dependants`); `formalize-statements` (accepted
   papers without locks, or with results not frozen yet); every `formalize-statements`: at most one
   statements PR open per roadmap; the roadmap's `definitions` paper first, then a paper only once
   that paper and all its dependencies have locks on `main`; `bibliographer <P>` for a paper that waits for it (an external paper
   without its source note, a verified internal paper without `catalogue/attribution/<P>.md`), then
   `revise` for a source correction (an audit with `Paper to correct: yes` and no `Corrected in version`
   line; not again after one closed without a merge);
   `propose-roadmap <R>` for an approved roadmap whose KNOWN.md is
   reviewed and that has no free item (`certify.py items --free`, or a write-paper task whose draw,
   `certify.py draw`, found none since its items last changed); `write-paper` in approved roadmaps whose
   `KNOWN.md` starts with `Reviewed by owner: <date>` and that have a free item, with fewer than
   `INCOGNITA_PAPERS_IN_REVIEW` papers in review (1: one at a time per roadmap) and fewer than
   `INCOGNITA_ACCEPTED_UNVERIFIED_MAX` accepted papers with an erratum not yet
   revised, or not verified (`definitions` papers need not be verified);
   `propose-roadmap -` every `INCOGNITA_PROPOSE_EVERY` nights if the owner sets it (0, the default:
   never; counted from the first night); else sleep `INCOGNITA_IDLE_SLEEP` and look again (no fallback
   task: never a `garden` or `bibliographer` without a target). At most one proposal at a time;
   when `INCOGNITA_ROADMAPS_WAITING_MAX` approved roadmaps wait for the owner's review of their
   KNOWN.md, the task asks for an extension only.
7. Quota, **per CLI** (owner, 2026-12-18: crossed nights). The authors' roles run on
   `INCOGNITA_CLI_AUTHOR` (`draft-judge` too: it judges for the authors), every review (`referee-scope`, `referee-proofs`, `review-statements`,
   `review-pr`, `review-roadmap`, the rubrics) on `INCOGNITA_CLI_REVIEWER` (`role_side`, `role_cli` in
   `scripts/lib.sh`); each CLI of the night (`claude`, `agy`) has its own quota state,
   `state/blocked-<cli>` (`<until> <reason>`). Before every task the loop reads the usage of each
   CLI (`usage_gate`; at most `INCOGNITA_USAGE_TTL` = 5 min old, always new after a task of that
   CLI); the gate never sleeps, it blocks a CLI: **weekly cap** (`INCOGNITA_WEEKLY_CAP`, set by
   `scripts/start-night.sh --cap`, for a night of Claude alone: never on a Gemini or a crossed night) reached: the CLI is blocked until the
   deadline, and the night stops (`loop.sh` exits 6; report, credentials removed) when every CLI of
   the night is; within `INCOGNITA_CAP_MARGIN` (3) points of the cap: only short tasks of that CLI
   start (the reviews and both referees; never `write-paper`, `prove`, `revise`,
   `formalize-statements`, `fix-pr`, `propose-roadmap`, `bibliographer`, `garden`); five-hour
   window exhausted: blocked until its reset; the weekly limit itself (100 %), cap or not: blocked
   until its weekly reset, or to the end of the night (then counted as at the cap); usage unreadable: with a cap, blocked 10 min; without
   one, the task starts (logged); a rate-limited session blocks its CLI until the reset. A task whose
   CLI is blocked is skipped, the other CLI's tasks go on; when every task that could start is
   blocked, the loop records a `quota-wait` and sleeps until the earliest reset (at most
   `INCOGNITA_IDLE_SLEEP`), still merging and rebasing at each pass. Claude's usage is read from the endpoint
   of the Tau Ceti pacer (`https://api.anthropic.com/api/oauth/usage`, fields `limits[]` of kind
   `weekly_all` and `session`, else `seven_day` and `five_hour`, `utilization` in percent) with the
   agents' token, read through `sudo` and given to `curl` on its standard input (never in an argument,
   a file or the log). A token of `claude setup-token` has the scope `user:inference` only: if the
   endpoint refuses it, the same figures are read through `tauceti status --json` (lean's own Claude
   login, the one of the Tau Ceti worker; it must then be valid for the whole night: `claude auth
   login`). Gemini's (`agy`) comes from `agy /usage` (weekly and five-hour buckets). A dry run reads
   the usage but never blocks. Pacing: with `INCOGNITA_PACE=0:100` (the owner's rule) or `off`, none;
   otherwise the Tau Ceti pacer of v1. A logged-out session stops the night (`state/logged-out`
   names the CLI). All waits end at the deadline.

Exits of `scripts/loop.sh`: 0 deadline, 3 a CLI logged out, 6 weekly cap reached by every CLI, 7 the agent's
`~/work` could not be prepared even after a repair, 1 fatal (night.sh restarts it). Exits of
`scripts/agent.sh`: 0 done (whatever the outcome), 3 Claude logged out (the night stops),
4 rate limited, 5 the infrastructure failed before the session (GitHub, git, a process of the agent
still running: not counted against the target; the loop backs off), 7 the preparation failed again
after one automatic repair of the agent's home (the night stops, with this reason in the report: check
the server, e.g. its disk and `sudo bash scripts/server/setup-agent-user.sh --check`, before the next
night). A session that ended normally without a commit
is recorded as `skip no-commit`: it counts towards tonight's limit (`INCOGNITA_MAX_FAILS`), never
towards parking; `INCOGNITA_NOCOMMIT_AFTER` of them in a row on the same state make the target wait
for a change (above). A session stopped by its time after pushing (`skip pushed-incomplete`, the
pull request is labelled `incomplete` and continued) counts the same way. Only a paper or a pull
request is ever parked. **A cut is never a failure of its target** (owner): a session stopped or
refused by a quota (`skip quota-cut`; also a stop by the weekly-cap watcher, `quota-cut weekly-cap`)
or stopped by its time when it was given less than its role's timeout because the deadline was near
(`skip deadline-cut`) counts for no limit: no failure, no fix round, no review without a verdict,
no draft round without progress. A session refused at its start (at most one turn, under a minute)
with a recognised limit message, or while a scoped limit of `limits[]` (one model's weekly limit,
`usage_scoped`) is at 100 %, waits for the reset; without either, the first refusal in a row waits
10 minutes and the next ones are failures (an invalid model or option no longer loops all night).
Limits and logouts are read from the CLI's standard error and its own error message (a result of
at most 3 lines and 600 bytes, or that of a refused session), never from the agent's words, and a
reset time read there is never later than 6 hours from now. The audit build of `main` is not
started when less than an hour is left before the deadline; a failed one is not tried again on the
same commit for `INCOGNITA_AUDIT_RETRY` (4 h: each try may take 1 h 20, and `prove`, `write-paper`
and the attribution audits wait for it), and the night report says so. A repair session that
changed nothing and asked the owner (an `Ask-owner:` line) labels its pull request `needs-human`:
the same failure would get the same answer.

**Interface with the audit (assumption to keep in sync with `scripts/Audit.lean`):** `lake exe audit
--check` exits 0/1 (CI), and `lake exe audit --status` prints one line per frozen statement,
`<P> <name> open|proved|refuted`, where `<P>` starts with the paper's `P<nnn>`. The loop runs it only in
its own clone of `main` (trusted after merge), cached per commit, never on agents' content. A paper is
"verified" when it has lock files and every statement of its number is `proved`, except statements
superseded by a resolved entry whose `Resolved by` line names another frozen statement of the same paper
(`superseded` in `scripts/certify.py`); "disputed" when `papers/<P>/errata.md` has an entry `## E<k>` with
neither a `Revised in` nor a `Resolved by` line (formats: papers/README.md). Both, and what
remains to freeze, are computed in one place, `scripts/certify.py states`, which the loop reads once per pass. Locks: `--new-locks` writes missing locks only; `--refresh-new-locks` (writing roles,
in their PR) rewrites only the locks absent from `origin/main`.

`scripts/night.sh` supervises one night (started by `scripts/start-night.sh`, see "Launching a
night"): a lock (`flock`), startup checks (clone on main and clean, disk, `gh`, sudo, agent user and
token, a one-line Claude session in the sandbox, the pacer, the Tau Ceti worker **not** running, the
weekly cap a percentage, the weekly usage below it and readable when a cap is set), the loop
restarted if it dies (3 deaths in 10 min: 20 min pause; not after exit 0, 3, 6 or 7), and at
the end the night report in `~/.incognita/logs/<night>-report.md`, also posted on the pinned issue
"Night reports". Its first lines: start and end, why the night stopped (deadline, weekly cap, Claude
logged out, signal, failed startup check), and the weekly usage at the start and at the end (and
how it was read), with the cap and the weekly reset. Then: (1) decisions for the owner (pull requests to merge, questions, roadmap proposals
with their veto windows, papers depending on a disputed paper, parked targets), (2) papers accepted, (3) statements
frozen, (4) results verified, (5) papers rejected, (6) roadmaps and directions (proposals approved
or vetoed, candidate directions added, exhausted roadmaps, dependency checks pending), (7) the
certification of the library (`scripts/certify.py report`, from the audit of main), (8) statistics.
The comment also carries the night's raw events (see "Statistics" below). Then, whatever the way out (but not after a dry run), it puts `REPLACE_ME` back in the token file
(see "The token").

State, outside the repository, in `~/.incognita/`: `state/nights/<night>/` (attempts per role and
target, `events.tsv` for the report and the statistics, `usage.tsv`: every reading of the usage), `state/lifetime/` (fix rounds per PR, failures per target),
`state/parked/` (targets parked after `INCOGNITA_PARK_AFTER` failures in all; delete the file to retry),
`state/audit/<sha>.txt`, `state/first-night` and `state/last-propose-night` (periodic proposals),
`state/candidates/<P>` (candidate directions to add for a merged paper: `<pr> <head> <P>`),
`state/marks/` (veto windows posted, roadmaps found exhausted…), `state/nocommit/` (sessions in a
row without a commit per role and target: `<state> <count> <first night> <role> <target>`),
`state/pending-statuses/` (statuses to set again), `state/audit/<sha>.failed` (a failed audit
build: not tried again on that commit for `INCOGNITA_AUDIT_RETRY`), `state/saved-at` (the time of
the state last saved or restored), `state/usage-last` and `state/usage-last-agy` (the latest
reading of the usage of each CLI: time, `ok` or `err`, figures or reason; never the token),
`state/usage-scoped` (the most used scoped limit of Claude's reading, if any), `state/blocked-<cli>`
(the quota state of a CLI: until when, and why; removed once past), `logs/<night>.log`,
`heartbeat` (one line a minute: time and activity).

**The state across nights.** The owner deletes the server between nights (the next one starts from
a snapshot), so what must outlive a night is saved at its end, after the report, in a trusted
comment of the issue "Night reports" (kind `night-state`: counters of `state/lifetime/`, `parked/`,
`marks/` of the last `INCOGNITA_MARKS_DAYS` days, `nocommit/`, `candidates/`, `first-night`,
`last-propose-night`, `last-rotation`; one checked line per entry in a fenced block; `state_save`
in `scripts/lib.sh`), and restored by `scripts/night.sh` at the start of the next night when it is
newer than the server's own state (`state_restore`; every entry is checked again when read back).
A night that could not read it does not save over it. So the limits "in all nights"
(`INCOGNITA_PARK_AFTER`, `INCOGNITA_FIX_LIMIT`, the rounds without progress of a draft…) hold across
nights. The other counters (revision rounds, rubric blocks) are read from the trusted comments of
each pull request, as before. The comment is public, like the repository: it holds counts, keys of
role and target, and commit hashes, nothing else.

## Statistics (`scripts/stats.py`, the site)

The state of a night lives only on the server, which the owner deletes between nights (owner request
of 2026-11-19: the statistics must not be lost with it; the loop's own counters are saved apart,
"The state across nights" above). So the night report (`post_night_report` in
`scripts/lib.sh`, at the end of the night and on `--stop`) carries the night's raw events: every line
of `events.tsv` (time, kind, role, target, text: tasks with their turns, seconds and dollars, merges,
rebases, waits, quota cuts, questions...) and of `usage.tsv` (every reading of the weekly usage, kind
`usage`), in a collapsed block

```
<details><summary>Raw events of the night of 2026-11-19 (part 1/1, 68 lines; read by scripts/stats.py)</summary>

<!-- incognita:events v1 night=2026-11-19 part=1/1 lines=68 -->
~~~tsv
2026-11-19 21:47:16	task	fix-pr	67	ok pushed #67 b0ebb5d1a324 (turns 19, 181s, $0.53)
~~~

</details>
```

appended to the report when both fit in one comment (`INCOGNITA_COMMENT_MAX`, 64 000 bytes), else
posted after it in comments of their own (kind `night-events`), as many as needed. Lines that are not
events or that look like a secret are left out; the others are cleaned as agent text is (`<!--`, `@`,
control characters). `scripts/stats-backfill.sh` (the owner's, run once) posted the nights of
2026-11-17 to 2026-11-19 in the same format, read over ssh; older nights are read from the task lists
of their reports (sessions only).

`scripts/stats.py` computes the statistics from GitHub and the repository only, never from the
server: the pull requests and the trusted comments of the loop (author: the owner's account; marker
on the first line), the events blocks and the night reports of the issue "Night reports" (a line is
counted once, whatever the number of comments carrying it), the merge commits and their trailers,
the locks and proof markers on `main` with their history, `certify.py` (levels), `errata.md` and
`statement-corrections.md`. It gives:

- production: papers written (agents, owner), accepted, rejected, in review; revision rounds
  (comments `revise`), repairs (`revise-fix`), days from the opening of the pull request to its
  merge; new versions; merges by the loop per role (trailer `Incognita-Role`);
- quality: referee verdicts (all reports, first reports), defects by class F/G/L/R/P (rows of the
  defect tables, each ID once per pull request), verdicts of the other reviews and of each rubric,
  per Lean pull request (roles `prove`, `formalize-statements`, or any rubric report) its fix rounds
  (`fix-pr`, `fix-pr-nochange`), reviews, blocks; errata and statement corrections per paper;
- formalisation: frozen and proved statements per paper, over time (the day each lock and proof
  marker reached `main`), papers by certification level; the Lean progress of each paper (the
  same bar on the main page) counts its results (`required_results`), not its statements: proved
  (`results_proved`: the green box of the PDF, `certify.py proved_results`), frozen, not frozen
  (owner, 2026-12-04); with `--audit`, the site computes it from the audit's statuses, as the PDFs;
- cost: sessions, hours and dollars (the API-equivalent cost Claude Code reports; the subscription
  bills by weekly usage) by role, per night (with merges, waits, idle time, quota cuts, the weekly
  usage at the start and the end of its runs from the night reports, and the points used), per paper
  and per Lean pull request (writing, reviews, rubrics); quota cuts (sessions cut, rate limits, stops
  at the weekly cap, waits by reason);
- cost by stage (AGENTS.md 5.5; owner, 2026-11-19): writing (`write-paper`), refereeing (the referees,
  `revise` and its repairs), acceptance (the loop's merges, no session), frozen statements
  (`formalize-statements`, `review-statements`), Lean proofs (`prove`), gardening, bibliography,
  other; a `review-pr`, a rubric or a `fix-pr` counts in the stage of the pull request it works on.
  Per paper, the cost of its sessions until its acceptance (the merge of the pull request that added
  it) and until its Lean verification (level 2: when its last lock or proof marker reached `main`);
- contributors: humans by GitHub login (their merged pull requests, the papers of `owner/*`
  branches), the `human_authors` of META.toml, agents by role (pull requests opened and merged,
  sessions), and models: sessions, hours and dollars by model. Since 2026-11-19 each task event
  records the model of its session (`(turns N, Ss, $C, model M)`, `(exit R, Ss, model M)`, written
  by `scripts/agent.sh`); older lines are `unrecorded`, except those of the backfilled nights, which
  take it from the night's log (`== session: <role> <target>, model <m>, …`;
  `stats.py events-block --log`);
- the interest score of each paper (the scope referee's /10 on the pull request that added it, its
  last report that gives one; the same reader as the site's cards) and their distribution;
- the size of the project over time (`project_size`; owner, 2026-12-22): lines of Lean, of the papers'
  LaTeX, and of the infrastructure (scripts and workflows, their tests, the rules and role files),
  with the longest files and functions of the infrastructure;
- the Lean library over time (the last commit of each day on `main`): files, lines, theorems and
  lemmas, definitions and deprecated aliases under `Incognita/` and `Statements/`; the lengths of the
  proofs now (lines from a theorem to the next top-level line);
- loop efficiency: the hours from opening to merge and the duration of the check "Build and check"
  (its last run on the head, GitHub check runs) by kind of pull request (paper, statements, proofs,
  literature, garden, scripted, human...); failed and skipped tasks by role and reason, parked
  targets, loop restarts;
- literature: the references of `literature/bibliography.json`, the source notes, the marks
  "(to be checked)" in the Lean files and the papers; candidate directions per roadmap
  (`directions.md`): total, open, taken (an open paper pull request of the roadmap names the entry),
  done (a paper on `main` lists it), dropped.

`python3 scripts/stats.py --json -` prints them (`GH_TOKEN` set; without a token, or when GitHub
cannot be read, what needs it is marked unavailable and the rest is still computed). The site
(`scripts/site.py`, workflow Site, every day) publishes them all as `stats.json`, and shows a few of
them on the page How it works (`html_site`). Tests: `scripts/test-stats.py` (fixtures, no network) and
the events block of the report in `scripts/test-lib.sh` (fake `gh`).

## Settings (environment variables)

| Variable | Default | Meaning |
|---|---|---|
| `INCOGNITA_DEADLINE` | (required by night.sh) | `HH:MM`, server time (UTC): no task starts if it cannot end before; start-night.sh sets it from the end in Paris time |
| `INCOGNITA_DEADLINE_EPOCH` | unset | the exact end (seconds since 1970), wins over `INCOGNITA_DEADLINE`; set by start-night.sh |
| `INCOGNITA_WEEKLY_CAP` | unset | weekly usage (percent, as on claude.ai, Settings, Usage, or `agy /usage`) at which no task starts any more and the night stops; for a night of Claude alone (owner, 2026-12-18: none on a Gemini or a crossed night, refused at the start); empty: no cap; set by `start-night.sh --cap` |
| `INCOGNITA_CAP_MARGIN` | `3` | within this many points of the cap, only short tasks (reviews, referees) |
| `INCOGNITA_USAGE_TTL` | `300` s | how long a reading of the usage serves between two tasks (a new one after every task) |
| `INCOGNITA_USAGE_URL`, `INCOGNITA_TAUCETI_BIN`, `INCOGNITA_TAUCETI_CONF` | the endpoint of the Tau Ceti pacer, `tauceti` in PATH, LMLExplore's `tauceti.toml` | where the usage is read (tests point them at fakes) |
| `INCOGNITA_PACE` | unset | `0:100` (always, the owner's rule; start-night.sh sets it): no pacing; `off`; else a Tau Ceti pace curve |
| `INCOGNITA_CLI_AUTHOR` / `_REVIEWER` | `claude` / the authors' | the CLI (`claude` or `agy`) of the authors' roles and of the reviews; set by start-night.sh |
| `INCOGNITA_MODEL_AUTHOR` / `_REVIEWER` | `opus` for `claude`, `gemini-4-neon` for `agy` | models of each side (a model of the side's CLI); per role: `INCOGNITA_MODEL_<ROLE>` (e.g. `INCOGNITA_MODEL_REFEREE_PROOFS`) |
| `INCOGNITA_MODEL_FREEZE` | the reviewers' model | model of `review-statements`, the freeze, run by the second family like every review (a model of the reviewers' CLI; owner, 2026-12-18 17:15): the frozen statements are what Lean holds the paper to, and their fidelity is not reviewed again after the merge (owner, 2026-11-25); `INCOGNITA_MODEL_REVIEW_STATEMENTS`, when set, wins |
| `INCOGNITA_MODEL_REVIEW_PROOFS` | the reviewers' model | model of `review-pr` on a proof PR (role `prove`), a model of the reviewers' CLI: the review only looks for duplicates and unused lemmas (AGENTS.md 6.8); `INCOGNITA_MODEL_REVIEW_PR`, when set, wins |
| `INCOGNITA_EFFORT_AUTHOR` / `_REVIEWER`, `INCOGNITA_MAX_TURNS` | `high` (`INCOGNITA_EFFORT`), `1000` | the level of each side (empty: none, for an `agy` slug that holds its level), and the turns of every session |
| `INCOGNITA_TIMEOUT_REVIEW` / `_WRITE` | `3600` / `14400` s | per role: `INCOGNITA_TIMEOUT_<ROLE>` (for example `INCOGNITA_TIMEOUT_WRITE_PAPER`); `INCOGNITA_TIMEOUT_REFEREE_SCOPE` is `7200`, `_REFEREE_PROOFS` `14400`; always capped by the night's end |
| `INCOGNITA_CAP_WATCH` | `600` s | during a session, the weekly usage is read this often; at the cap the session is stopped (its commits kept as an `incomplete` draft); `0`: never |
| `INCOGNITA_MIN_REVIEW` / `_MIN_WRITE` | `900` / `1800` s | a task starts only with this much time left (and 5 min more, `task_budget` in `loop.sh`) |
| `INCOGNITA_MIN_<ROLE>` | `INCOGNITA_MIN_REFEREE_SCOPE=1800`, `INCOGNITA_MIN_REFEREE_PROOFS=3600` s | the same, per role (e.g. `INCOGNITA_MIN_FIX_PR`): a 4 h `referee-proofs` does not start with 15 min left. A session given less than its role's timeout that runs out of time is a deadline cut, never a failure nor a round without progress |
| `INCOGNITA_AUDIT_RETRY` | `14400` s | a failed audit build of `main` is tried again on the same commit only after this long |
| `INCOGNITA_MARKS_DAYS` | `30` | marks set at most this many days ago are saved with the state across nights |
| `INCOGNITA_AUTOMERGE` | `papers,literature,proofs,exploration,directions,statements,corrections` | merge categories (D15; `statements` since 2026-11-17; `corrections`, statement corrections and errata in a statements PR, since 2026-11-25, after `review-statements`); empty: none. `roadmap` is never a category: proposals merge only after their scripted approval |
| `INCOGNITA_VETO_NIGHTS` | `2` | nights of veto window before a proposal inside an existing domain is approved |
| `INCOGNITA_PROPOSE_EVERY` | `0` | nights between two periodic roadmap proposals; `0` (the default for the first nights): never (proposals of exhausted roadmaps still happen) |
| `INCOGNITA_ROADMAPS_WAITING_MAX` | `2` | approved roadmaps whose KNOWN.md the owner has not reviewed, beyond which only extensions are proposed |
| `INCOGNITA_PAPERS_IN_REVIEW` | `1` | papers in open PRs per roadmap: one at a time (owner, 2026-12-24) |
| `INCOGNITA_ACCEPTED_UNVERIFIED_MAX` | `1` | `write-paper` runs in a roadmap only while it has fewer accepted papers than this that have an erratum not yet revised or are not Lean-verified (`definitions` papers need not be verified) (D5); `1` (owner, 2026-11-17): formalise everything accepted before writing a new paper |
| `INCOGNITA_MAX_FAILS` | `2` | failed attempts (and sessions without a commit, or stopped after pushing) per role and target per night; sessions cut by a quota, the weekly cap or the deadline do not count |
| `INCOGNITA_FIX_LIMIT`, `INCOGNITA_REVISION_ROUNDS` | `10`, `4` | fix rounds of a non-paper PR (statements, proofs, literature…), then `needs-human` (`3` until 2026-11-17: a Lean pull request often needs several review rounds); revision rounds of a paper, then `rejected`. Sessions cut by a quota, the weekly cap or the deadline count for neither |
| `INCOGNITA_PAPER_BUILD_REPAIRS` | `3` | repair rounds of a paper PR's failed build in a row (no green build of the PR in between: a cause outside the paper, a broken tool), then `needs-human` (never closed: owner, 2026-11-15); the count starts again when the owner removes the label |
| `INCOGNITA_NOCOMMIT_AFTER`, `INCOGNITA_NOCOMMIT_NIGHTS` | `2`, `3` | sessions in a row that end normally without a commit on the same state of their target (the head of a PR; `main` for any other target): the target then waits for a new head (or a new `main`), at most this many nights; listed in the night report. Never a failure, never parked |
| `INCOGNITA_RUBRICS` | `correctness,reuse,scope,attribution,api-design,generality,placement,naming,documentation,proof-quality,quality-pass` | Tau Ceti's rubrics that review the Lean PRs (always run in this order, whatever the order given; unknown names ignored); empty: none, a Lean PR then merges on its Incognita review alone. Each is a review session (`INCOGNITA_MODEL_REVIEWER`, `INCOGNITA_TIMEOUT_REVIEW`; per rubric `INCOGNITA_MODEL_RUBRIC_<NAME>`, `INCOGNITA_TIMEOUT_RUBRIC_<NAME>`, e.g. `INCOGNITA_TIMEOUT_RUBRIC_API_DESIGN`) |
| `INCOGNITA_BLOCK_LIMIT` | `2` | heads of a Lean PR on which a rubric gave `block` (counted from the trusted reports), then `needs-human`; `1`: the first block goes to the owner |
| `INCOGNITA_SET_ASIDE_AFTER` | `3` | continuation rounds **in a row without progress** of a new paper (role `write-paper`) still labelled `incomplete`, then the loop closes it with the label `set-aside` (too hard for now; items covered until the owner reopens it; branch kept). No limit on the rounds while it progresses. Progress: a summary line `Progress: <label>` naming the `\label` of a theorem, proposition, lemma or corollary of `paper.tex` that is new at the pushed head (`result_labels`); a round without a commit, refused, or without that line counts as none; sessions cut by a quota, the weekly cap or the deadline, or given less than their role's timeout, do not count |
| `INCOGNITA_DRAFT_INTEREST` | `7` | the research phase of a new paper ends when `draft-judge` rates its interest this high (out of 10; AGENTS.md §3; owner, 2026-12-19) |
| `INCOGNITA_DRAFT_JUDGEMENTS` | `4` | ...or after this many judgements of the draft (or after a research round without a new result); then the paper goes to the referees as it stands |
| `INCOGNITA_DRAFT_ROUNDS_NIGHT` | `4` | continuation rounds of one paper draft per night (cut sessions aside): one draft never takes the whole night |
| `INCOGNITA_PARK_AFTER` | `4` | failures of a role on a paper or a pull request, all nights, before it is parked (listed in the night report); a roadmap or `-` is never parked |
| `INCOGNITA_ROTATION_EVERY` | `40` | one `garden`/`bibliographer` task every n tasks (1 `garden` every 80 tasks; owner, 2026-12-25) |
| `INCOGNITA_IDLE_SLEEP` | `300` s | sleep when nothing can be done |
| `INCOGNITA_DRY_RUN` | `0` | `1`: one pass, prints the task, changes nothing |
| `INCOGNITA_LIBRARY_INDEX_BYTES` | `30000000` | size cap of `.agents/library-index.md` (the library index, above) |
| `INCOGNITA_PRIVATE_KNOWN` | unset | a directory outside the repository with `<Roadmap>.md` files of private KNOWN entries, given to the sessions of that roadmap as `.agents/known-private.md` |
| `INCOGNITA_CHECK_LOGIN` | `1` | night.sh tries one tiny session at startup |
| `INCOGNITA_AGENT_MEMORY` | `6G` | `MemoryMax` of a session |
| `INCOGNITA_AGENT_BIN` | `/opt/incognita/bin` | root-owned directory of the sessions' Claude Code |
| `INCOGNITA_BUNDLE_MAX` | `50000000` | bytes: the largest output bundle of a session |
| `INCOGNITA_BOT_NAME`, `INCOGNITA_BOT_EMAIL` | `Incognita agents (prevostad)`, `prevostad@users.noreply.github.com` | author and committer of every commit the loop pushes (squashed sessions, scripted commits) |
| `INCOGNITA_REPO`, `INCOGNITA_HOME`, `INCOGNITA_AGENT_USER`, `INCOGNITA_EXCHANGE`, `INCOGNITA_AGENT_ENV` | `~/Incognita`, `~/.incognita`, `incognita-agent`, `/srv/incognita`, `/etc/incognita/agent.env` | paths |

## Setup (once, on the server)

1. The loop's clone: `git clone https://github.com/prevostad/Incognita ~/Incognita`, built once
   (`bash scripts/build.sh Incognita`); `gh` logged in; `lean` has sudo without password.
2. `sudo bash scripts/server/setup-agent-user.sh` (idempotent): system packages (LaTeX with TikZ,
   `pdftotext`, Python with numpy/scipy/matplotlib), the user `incognita-agent`,
   `/srv/incognita/{in,out,template}`, the token
   file, elan and the toolchain, Claude Code in `/opt/incognita/bin` (root-owned; the binary of
   `lean`'s native install, same version), an anonymous clone, a full copy of `.lake`, and a
   sandbox test. `--skip-lake` skips the 8 GB copy;
   `--check` only runs the sandbox test.
3. The token: see "The token" below (a new one before every night).
4. Tests: `bash scripts/test-lib.sh` (it also runs `scripts/test-stats.py`), `bash scripts/test-loop.sh`
   and `bash scripts/test-start.sh` (offline; the last one: the end of a night in Paris time across the changes of hour, the cap,
   the answers of the usage endpoint and of `tauceti status`, the decisions before a task, the env
   file, the capture of the token from a fake `claude setup-token`; its env file is a throwaway path),
   `INCOGNITA_REPO=<scratch clone of main> bash scripts/server/test-sandbox.sh` (sandbox, no Claude
   session, never during a night: isolation, the toolchain read-only, claude, lake, latexmk and
   Python in the sandbox, the cleaning of the home, the attacks of persistence between sessions —
   skip-worktree, replace refs, grafts, a common directory with a smudge filter, `~/.local`,
   `/dev/shm`, `/run/lock`, IPC —, leftover processes, the repair of a broken `~/work`, and the
   attack of a clean filter plus a symbolic link in the output directory; its token file is a
   throwaway copy).

## The token (the owner's choice: never kept)

The sessions authenticate with a long-lived token of the owner's subscription in
`/etc/incognita/agent.env` (root only, mode 600; line `CLAUDE_CODE_OAUTH_TOKEN=sk-ant-…`), read by
`systemd-run` (`EnvironmentFile`), never visible to the sessions' files; the loop reads it only
through `sudo`, to read the weekly usage (`usage_fetch`: given to `curl` on its standard input). The
owner does not want it kept on the server or in its snapshots, so:

- **before every night**, a new one: `scripts/start-night.sh` runs `claude setup-token` (the owner
  follows the link and pastes the code, as with `claude auth login`), captures the token from its
  output on a pseudo-terminal (`scripts/capture-token.py`: what may be a token is held back, every
  token is shown as `sk-ant-oat01-[hidden]`, the command sees a terminal at least 200 columns wide
  so that the token is never broken across lines; the token reaches start-night.sh on a file
  descriptor), and writes it with `sudo install`/`sudo tee` (mode 600, root): it is never printed,
  logged or written elsewhere. If the capture fails, nothing is launched. By hand (or with
  `--keep-token`): `claude setup-token`, then `sudo nano /etc/incognita/agent.env` and replace
  `REPLACE_ME`. Such a token has the scope `user:inference` only (seen in its login link);
- `scripts/night.sh` refuses to start without it (startup check "a Claude token is in …", with
  these instructions in the log and the report); `start-night.sh` removes a token it created when
  the night does not start (refused, failed, Ctrl-C before the launch);
- at the end of every night (normal end, failed startup check, Ctrl-C, TERM), `night.sh` rewrites
  the file with the placeholder `REPLACE_ME` (`sudo install -m 600 -o root`), and logs it. A dry run
  leaves the file alone. After a night that could not clean up (`kill -9`, reboot), and before any
  snapshot: `bash scripts/night.sh --reset-token`.

The old tokens should also be revoked from the account's settings when the owner wants them gone.

## Launching a night

One command, as `lean` in `~/Incognita` on `main` (an SSH session; tmux is not needed, the night
gets its own), never at the same time as the Tau Ceti worker:

```
bash scripts/start-night.sh 8h claude            # Claude (Opus, high) for every role, for 8 h
bash scripts/start-night.sh 8h gemini            # Gemini (4 Neon, high) for every role
bash scripts/start-night.sh 8h claude gemini     # crossed: authors Claude, reviewers Gemini
bash scripts/start-night.sh 8h gemini claude     # crossed: authors Gemini, reviewers Claude
bash scripts/start-night.sh 02:45 claude:opus:xhigh --cap 88%   # until the next 02:45 in Paris
```

The first family runs the authors' roles, the second every review, the freeze (`review-statements`)
included; without a second, the first runs both. Every role takes its side's model at the high
level, whatever the task (Opus for Claude, Gemini 4 Neon for Gemini), unless given. A family is `claude` or `gemini`, with an
optional `:model` and `:level` (`low` to `max`, default `high`; none for an `agy` slug that holds
its level, e.g. `gemini:gemini-4-neon-high`). The crossed nights (owner, 2026-12-18) compare the two
families on the same work, as in the witness paper.

The end is a time `HH:MM` in Paris (its next occurrence: Monday 02:45 when launched on Sunday
evening; the changes of hour are handled, and a time that does not exist that night is refused) or a
duration; the server runs in UTC, `night.sh` gets both `INCOGNITA_DEADLINE` (UTC) and the exact
`INCOGNITA_DEADLINE_EPOCH`. The cap (`--cap`, optional) is for a night of Claude alone, as before (owner,
2026-12-18): the weekly figure of claude.ai (Settings, Usage) at which the night stops; a Gemini or a
crossed night has its end time only (`--cap` refused). A CLI at its weekly or five-hour limit waits
for its reset, the other side's tasks go on. Steps:

1. it prints what it understood (the end, the authors' and the reviewers' family, model and level,
   the cap), and asks for confirmation (`--yes`: no question). It refuses at
   once if a night runs (lock, or the tmux session `incognita` exists) or if the Tau Ceti worker runs;
2. for Gemini, it checks that `agy` is signed in and stages its auth in `/etc/incognita/agy-auth`
   (root, mode 700; installed in the agent's home before each `agy` session, wiped at the end of
   the night); for Claude, it creates the token (see "The token"; `--keep-token` reuses the one in
   the env file);
3. it reads the weekly usage of each CLI and prints it; at the cap or above, nothing starts. If the
   endpoint refuses the token and `tauceti status` cannot read it either, it asks whether to launch
   without a cap (`--yes`: no launch);
4. it starts `scripts/night.sh` in the tmux session `incognita` (with `INCOGNITA_PACE=0:100`, the
   deadline, `INCOGNITA_CLI_*`, `INCOGNITA_MODEL_*`, `INCOGNITA_EFFORT_*`, `INCOGNITA_WEEKLY_CAP`, and
   the other `INCOGNITA_*` variables of its environment, e.g.
   `INCOGNITA_PRIVATE_KNOWN`), follows the startup checks for up to 3 minutes, and says whether the
   loop started (or which checks failed: the night then ended, report written, token removed).

To follow: `tmux attach -t incognita` (detach: Ctrl-b then d), `tail -f ~/.incognita/logs/<date>.log`,
`cat ~/.incognita/heartbeat`. To stop early: `bash scripts/start-night.sh --stop` (Ctrl-C in the
session: the running session is stopped, the report written, the token removed). Dry run (startup
checks, then one pass that only prints, in the foreground, no new token): `bash
scripts/start-night.sh 8h claude gemini --dry-run`. By hand, without the launcher: in `tmux`, after
putting a new token in the env file, `INCOGNITA_PACE=0:100 INCOGNITA_DEADLINE=02:45
INCOGNITA_CLI_AUTHOR=claude INCOGNITA_WEEKLY_CAP=88 bash scripts/night.sh` (`INCOGNITA_DEADLINE` is then server time).
