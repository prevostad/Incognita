#!/usr/bin/env python3
"""Offline test of scripts/stats.py on fixtures: a small repository (papers, locks, proof markers,
errata, merge trailers) and GitHub answers in files (pull requests, their comments, the issue "Night
reports" with events blocks and an older report). No network, no token. Needs git and Python 3.11+.
Usage: python3 scripts/test-stats.py (also run by scripts/test-lib.sh). Owner request of 2026-11-19.
"""
import importlib.util
import json
import os
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import stats as S  # noqa: E402

S.REPO, S.OWNER, S.TOKEN = "owner/repo", "owner", ""
os.environ.pop("INCOGNITA_REPORT_ISSUE", None)
fails = 0


def ok(name, cond):
    global fails
    print(("ok   " if cond else "FAIL ") + name)
    if not cond:
        fails += 1


def write(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8", newline="\n") as f:
        f.write(text)


def sh(repo, *args, date="2026-11-17T12:00:00+00:00"):
    env = dict(os.environ, GIT_AUTHOR_DATE=date, GIT_COMMITTER_DATE=date, GIT_AUTHOR_NAME="t",
               GIT_AUTHOR_EMAIL="t@t", GIT_COMMITTER_NAME="t", GIT_COMMITTER_EMAIL="t@t")
    subprocess.run(["git", "-C", repo, *args], check=True, capture_output=True, env=env)


SHA = "0123456789abcdef0123456789abcdef01234567"


def comment(kind, body, at, login="owner", sha=SHA):
    return {"user": {"login": login}, "created_at": at, "html_url": "https://x/%s" % at,
            "body": "<!-- incognita:%s:%s -->\n%s" % (kind, sha, body)}


def pr(n, role, target, title, ref, state="closed", merged=None, labels=(), login="owner", fork=False,
       created="2026-11-15T10:00:00Z", extra="", sha=""):
    body = ("Role: `%s`. Target: `%s`. Model: `opus`.\n\nSummary.%s" % (role, target, extra) if role
            else "A human pull request.")
    return {"number": n, "title": title, "body": body, "state": state, "merged_at": merged, "created_at": created,
            "closed_at": merged, "labels": [{"name": x} for x in labels], "user": {"login": login},
            "head": {"ref": ref, "sha": sha, "repo": {"full_name": "mallory/repo" if fork else "owner/repo"}},
            "base": {"repo": {"full_name": "owner/repo"}}}


LEAN_A = """import Mathlib

/-! # A -/

namespace Incognita

/-- A def. -/
def f (n : Nat) : Nat := n + 1

theorem f_pos (n : Nat) : 0 < f n := by
  unfold f
  omega

@[simp] lemma f_zero : f 0 = 1 := rfl

-- (to be checked) against [LS]
@[deprecated (since := "2026-11-18")] alias f_pos' := f_pos

end Incognita
"""
DIRECTIONS = "# Candidate directions of BB\n\n" + "".join(
    "## C%d (2026-11-15, from P001v1 oq:q%d)\n- Statement: q%d\n- Source: P001\n- Rating: high\n%s\n"
    % (k, k, k, "Dropped (2026-11-16, garden, m): known.\n" if k == 1 else "") for k in (1, 2, 3, 4))


with tempfile.TemporaryDirectory() as t:
    # ---- the repository: two papers, two frozen statements of P001 (one proved), errata
    repo = os.path.join(t, "repo")
    os.makedirs(repo)
    sh(repo, "init", "-q", "-b", "main")
    write(os.path.join(repo, "papers/P001-alpha/META.toml"),
          'roadmap = "BB"\nkind = "internal"\nversion = 1\nhuman_authors = ["A. Owner"]\n')
    write(os.path.join(repo, "papers/P001-alpha/paper.tex"), "\\title{P001-alpha}\nA bound [LS] (to be checked).\n")
    write(os.path.join(repo, "papers/P002-beta/META.toml"), 'roadmap = "BB"\nkind = "internal"\nversion = 1\ndirections = ["C2"]\n')
    write(os.path.join(repo, "papers/P002-beta/paper.tex"), "\\title{P002-beta}\n")
    write(os.path.join(repo, "roadmaps/BB/ROADMAP.md"), "# Roadmap\n\n| | |\n|---|---|\n| Status | **approved** (2026-11-14) |\n\n"
          "## Open directions\n\n- **D1. One.** Text.\n")
    write(os.path.join(repo, "roadmaps/BB/directions.md"), DIRECTIONS)
    write(os.path.join(repo, "literature/bibliography.json"), json.dumps({"A20": {}, "B21": {}}))
    write(os.path.join(repo, "literature/notes/A20.md"), "# A20\n")
    write(os.path.join(repo, "literature/notes/TEMPLATE.md"), "# Template\n")
    write(os.path.join(repo, "papers/P001-alpha/errata.md"), "# Errata\n\n## E1 (2026-11-18, prove, m)\n\n- Frozen statement: `x`\n")
    write(os.path.join(repo, "papers/P001-alpha/statement-corrections.md"),
          "# Corrections\n\n## SC1 (2026-11-18, prove, m)\n\n- Resolved by #9\n")
    sh(repo, "add", "-A")
    sh(repo, "commit", "-qm", "P001: the paper (#1)\n\nIncognita-Role: write-paper\nIncognita-Reviews: referee-scope=accept referee-proofs=accept",
       date="2026-11-16T12:00:00+00:00")
    write(os.path.join(repo, "Statements/P001/a.lock"), "x\n")
    write(os.path.join(repo, "Statements/P001/b.lock"), "y\n")
    write(os.path.join(repo, "Statements/P001/a.lean"), "theorem a : True := sorry\n")
    write(os.path.join(repo, "Incognita/A.lean"), LEAN_A)
    sh(repo, "add", "-A")
    sh(repo, "commit", "-qm", "P001 statements (#3)\n\nIncognita-Role: formalize-statements\nIncognita-Reviews: review-statements=approve",
       date="2026-11-17T12:00:00+00:00")
    write(os.path.join(repo, "catalogue/results/P001-a.toml"), 'paper = "P001-alpha"\nstatus = "proved"\n')
    write(os.path.join(repo, "Statements/P002/c.lock"), "z\n")
    write(os.path.join(repo, "catalogue/results/P002-c.toml"), 'paper = "P002-beta"\nstatus = "proved"\n')
    write(os.path.join(repo, "Incognita/B.lean"), "theorem g : True := by\n  trivial\n")
    sh(repo, "add", "-A")
    sh(repo, "commit", "-qm", "Docs by the owner (#6)", date="2026-11-18T12:00:00+00:00")

    # ---- GitHub
    fx = os.path.join(t, "fx")
    pulls = [pr(1, "write-paper", "BB", "P001: alpha", "agent/write-paper-1", merged="2026-11-16T10:00:00Z",
                created="2026-11-14T10:00:00Z", sha="a" * 40),
             pr(2, "write-paper", "BB", "P002: beta", "owner/beta", labels=["rejected"]),
             pr(3, "formalize-statements", "P001-alpha", "P001 statements", "agent/formalize-statements-1",
                merged="2026-11-17T10:00:00Z"),
             pr(4, "write-paper", "BB", "P009: from a fork", "agent/write-paper-9", state="open", fork=True),
             pr(5, None, None, "Docs", "docs/x", merged="2026-11-18T10:00:00Z", sha="b" * 40),
             pr(7, "write-paper", "BB", "P003: by someone else", "agent/write-paper-7", state="open", login="mallory"),
             pr(8, "write-paper", "BB", "P010: gamma", "agent/write-paper-8", state="open", extra=" Serves C3."),
             pr(10, None, None, "Typo", "fix/typo", login="alice", created="2026-11-18T08:00:00Z",
                merged="2026-11-18T10:00:00Z")]
    write(os.path.join(fx, "pulls.json"), json.dumps(pulls))
    run = {"name": "Build and check", "started_at": "2026-11-15T10:00:00Z", "completed_at": "2026-11-15T10:12:00Z"}
    write(os.path.join(fx, "checks", "a" * 40 + ".json"),
          json.dumps({"check_runs": [run, {"name": "Compile papers", "started_at": "2026-11-15T10:00:00Z",
                                           "completed_at": "2026-11-15T11:00:00Z"}]}))
    write(os.path.join(fx, "checks", "b" * 40 + ".json"),
          json.dumps({"check_runs": [dict(run, completed_at="2026-11-15T10:30:00Z")]}))
    c1 = [comment("referee-scope", "Verdict: major\n\n| ID | Class | Node | Step | Defect | Fix |\n|---|---|---|---|---|---|\n"
                  "| SC1.1 | G | sec:intro | claim | x | y |\n| SC1.2 | P | sec:x | s | x | y |\n\n---\n:robot: `gemini-4-neon-high` (role `referee-scope`)\n", "2026-11-14T11:00:00Z"),
          comment("referee-proofs", "Verdict: minor\n\n| PF1.1 | L | lem:a | 2 | x | y |\n", "2026-11-14T11:10:00Z"),
          comment("revise", "Revision round 1 of 4: pushed.", "2026-11-14T12:00:00Z"),
          comment("referee-scope", "Verdict: accept\n\n| Criterion | State | Summary |\n|---|---|---|\n"
                  "| Interest | 7/10 | A solid and useful result for the field, clearly new. |\n\n"
                  "| SC2.1 | P | sec:y | s | x | y |\n\n## Previous defects G, L and R\n\n"
                  "| SC1.1 (G) | yes | fixed |\n| SC1.2 | P | sec:x | s | repeated | y |\n", "2026-11-15T11:00:00Z"),
          comment("referee-proofs", "Verdict: accept\n", "2026-11-15T11:10:00Z"),
          comment("referee-scope", "Verdict: reject\n\n| SC9.1 | F | x | x | x | x |\n", "2026-11-15T12:00:00Z", login="mallory")]
    write(os.path.join(fx, "comments", "1.json"), json.dumps(c1))
    c2 = [comment("referee-scope", "Verdict: reject\n\n| SC1.1 | F | thm:main | known | x | y |\n", "2026-11-16T11:00:00Z"),
          comment("rejected", "Closed by the script.", "2026-11-16T11:01:00Z")]
    write(os.path.join(fx, "comments", "2.json"), json.dumps(c2))
    c3 = [comment("review-statements", "Verdict: request_changes\n", "2026-11-16T13:00:00Z"),
          comment("fix-pr", "Fix round: pushed.", "2026-11-16T14:00:00Z"),
          comment("review-statements", "Verdict: approve\n", "2026-11-16T15:00:00Z"),
          comment("rubric-correctness", "Verdict: approve\n", "2026-11-16T16:00:00Z"),
          comment("rubric-reuse", "Verdict: block\n", "2026-11-16T16:10:00Z"),
          comment("fix-pr-nochange", "Fix round: no change.", "2026-11-16T17:00:00Z"),
          comment("rubric-reuse", "Verdict: approve\n", "2026-11-16T18:00:00Z")]
    write(os.path.join(fx, "comments", "3.json"), json.dumps(c3))
    write(os.path.join(fx, "issues.json"), json.dumps([{"number": 9, "title": "Night reports", "user": {"login": "owner"}},
                                                      {"number": 8, "title": "Night reports", "user": {"login": "mallory"}}]))
    ev = os.path.join(t, "events.tsv")
    write(ev, "\n".join([
        "2026-11-16 21:00:00\ttask\twrite-paper\tBB\tok pr #1 (turns 10, 3600s, $10.5)",
        "2026-11-16 22:00:00\ttask\treferee-scope\t1\tok verdict major https://x (turns 5, 600s, $2.25)",
        "2026-11-16 22:30:00\ttask\tformalize-statements\tP001-alpha\tok pr #3 (turns 9, 1200s, $4)",
        "2026-11-16 23:00:00\ttask\trubric-reuse\t3\tok verdict block (turns 3, 300s, $1)",
        "2026-11-16 23:10:00\ttask\tfix-pr\t3\tskip quota-cut partial (turns 1, 60s, $0.5)",
        "2026-11-16 23:11:00\tquota\tfix-pr\t3\trate limited until 01:00",
        "2026-11-16 23:12:00\tquota-wait\t-\t-\t3600s (rate limit)",
        "2026-11-17 01:00:00\tmerge\tformalize-statements\t3\tstatements — P001 statements",
        "2026-11-17 01:01:00\ttask\treview-pr\t5\tfail agent.sh exit 1 (exit 1, 30s)",
        "2026-11-17 01:02:00\task-owner\treview-pr\t5\tleaked sk-ant-oat01-ABCDEFGHIJKLMNOPQRSTUVWXYZ by mistake",
        "2026-11-17 01:04:00\ttask\tprove\tP002-beta\tok pr #11 (turns 2, 100s, $2, model sonnet)",
        "not an event line",
        "2026-11-17 01:03:00\tidle\t-\t-\t1200s"]) + "\n")
    us = os.path.join(t, "usage.tsv")
    write(us, "2026-11-16 20:59:00\tusage\t-\t-\tok 40 1795399200 4 1795111800 lean\n"
              "2026-11-17 01:05:00\tusage\t-\t-\tok 52 1795399200 30 1795111800 lean\n")
    parts = S.events_block("2026-11-16", [ev, us, os.path.join(t, "missing.tsv")])
    ok("events-block: one part, the secret and the stray line left out",
       len(parts) == 1 and "sk-ant" not in parts[0] and "not an event" not in parts[0] and "lines=13" in parts[0]
       and "2 lines left out" in parts[0])
    small = S.events_block("2026-11-16", [ev, us], budget=900)
    ok("events-block: split under the budget, nothing lost",
       len(small) > 1 and all(len(p.encode()) <= 900 for p in small)
       and sum(len(b[4]) for p in small for b in S.read_blocks(p)) == 13)
    try:
        S.events_block("../x", [ev])
        ok("events-block: a bad night name is refused", False)
    except ValueError:
        ok("events-block: a bad night name is refused", True)
    report_old = ("# Night report 2026-11-14\n\n2026-11-14 21:00 → 2026-11-15 05:00 (server time). Stopped: deadline.\n\n"
                  "Weekly usage of the subscription (claude.ai, Settings, Usage): 10 % (read with lean's Claude login "
                  "(tauceti status)) at the start, 20 % (read with lean's Claude login (tauceti status)) at the end; cap 90 % "
                  "(INCOGNITA_WEEKLY_CAP); weekly reset 2026-11-23 02:00 UTC.\n\n## 8. Machine statistics\n\n<details>\n\nTasks:\n\n"
                  "- 23:50 referee-proofs 1: ok verdict major https://x (turns 4, 400s, $1.5)\n"
                  "- 00:10 revise 1: ok pushed #1 abc (turns 20, 1000s, $6)\n\n</details>\n")
    report_new = ("# Night report 2026-11-16\n\n2026-11-16 20:58 → 2026-11-17 01:06 (server time). Stopped: deadline.\n\n"
                  "Weekly usage of the subscription (claude.ai, Settings, Usage): 40 % at the start, 52 % at the end; cap 90 % "
                  "(INCOGNITA_WEEKLY_CAP).\n\n## 8. Machine statistics\n\n<details>\n\nTasks:\n\n"
                  "- 21:00 write-paper BB: ok pr #1 (turns 10, 3600s, $10.5)\n\n</details>\n\n" + parts[0])
    c9 = [comment("night-report", report_old, "2026-11-15T05:00:00Z"),
          comment("night-report", report_new, "2026-11-17T01:06:00Z"),
          {"user": {"login": "owner"}, "created_at": "2026-11-19T10:00:00Z",
           "body": "# Backfill of the night of 2026-11-16\n\n" + parts[0]},   # a backfill of the same night
          {"user": {"login": "mallory"}, "created_at": "2026-11-19T11:00:00Z",
           "body": S.events_block("2026-11-20", [ev])[0]}]
    write(os.path.join(fx, "comments", "9.json"), json.dumps(c9))

    d = S.collect(repo, fx)
    p, q, f, c = d["production"], d["quality"], d["formalisation"], d["cost"]
    ok("github read from the fixtures", d["github"]["available"] and d["github"]["report_issue"] == 9)
    ru = d["reuse"]
    ok("reuse: every paper on main, its origin (unknown without the field), citations both ways",
       set(ru["papers"]) == {"P001", "P002"} and all(v["origin"] == "unknown" for v in ru["papers"].values())
       and ru["edges"] == sum(len(v["depends_on"]) for v in ru["papers"].values())
       and all(k in ru["papers"][q]["cited_by"] for k, v in ru["papers"].items() for q in v["depends_on"] if q in ru["papers"]))
    ok("production: agents' and owner's papers only (no fork, no other account)",
       p["written"] == 3 and p["accepted"] == 1 and p["rejected"] == 1 and p["in_review"] == 1 and p["by"]["owner"]["rejected"] == 1)
    ok("production: days to acceptance, revision rounds",
       p["papers"][0]["days_to_accept"] == 2.0 and p["papers"][0]["revision_rounds"] == 1
       and p["papers"][0]["scope_reports"] == 2)
    ok("quality: referee verdicts (minor read as major; another account ignored)",
       q["referee_verdicts"]["referee-scope"] == {"major": 1, "accept": 1, "reject": 1}
       and q["referee_verdicts"]["referee-proofs"] == {"major": 1, "accept": 1})
    ok("quality: first-round verdicts", q["referee_first_round"]["referee-scope"] == {"major": 1, "reject": 1})
    ok("quality: defects by class, each ID once, not the table of previous defects",
       q["defects"]["referee-scope"] == {"fatal": 1, "gap": 1, "error": 0, "unclear": 0, "style": 2}
       and q["defects"]["referee-proofs"]["error"] == 1)
    ok("quality: defects by refereeing round",
       q["defects_by_round"]["referee-scope"]["1"] == {"fatal": 1, "gap": 1, "error": 0, "unclear": 0, "style": 1}
       and q["defects_by_round"]["referee-scope"]["2"]["style"] == 1)
    ok("quality: every defect kept with its pull request, round, referee_model and criteria",
       len(q["defects_detail"]) == 5
       and all(set(x) == {"pr", "paper", "referee", "round", "referee_model", "id", "class", "criteria"}
               for x in q["defects_detail"])
       and q["defects_detail"][0]["referee_model"] == "gemini-4-neon-high"
       and q["defects_detail"][2]["referee_model"] is None)
    # 2026-12-01: classes as words (old letters still read), 7-column Criterion first, legacy 6-column fallback
    ok("defects: old letters and new words", S.defect_class("G") == "gap" and S.defect_class("unclear") == "unclear"
       and S.defect_class("Style") == "style" and S.defect_class("X") is None)
    ok("defects: 7-column Criterion column and legacy 6-column fallback (Fix column never overrides Named criterion)",
       S.defect_criteria(" W6, W17 | sec:a | s | symbols reused | fix |") == ["W6", "W17"]
       and S.defect_criteria(" Bibliography | sec:a | s | missing key | fix per W14 |") == ["Bibliography"]
       and S.defect_criteria(" sec:a | W6, W17 | symbols reused | fix |") == ["W6", "W17"]
       and S.defect_criteria(" sec:a | step 2 | Bibliography: a key is missing | add it (see W14) |") == ["Bibliography"]
       and S.defect_criteria(" lem:a | 2 | Ready for Lean: quantifiers | x |") == ["Ready for Lean"]
       and S.defect_criteria(" sec:a | s | x | y |") == ["unspecified"])
    rows = ("Verdict: major\n\n"
            "| SC1.1 | unclear | W16 | sec:a | s | no curves | add |\n"
            "| SC1.2 | gap | Novelty | lem:b | 3 | already known in part | compare |\n")
    ok("defects: a report in the new 7-column format", [(i, S.defect_class(c), S.defect_criteria(r)) for i, c, r in S.DEFECT.findall(rows)]
       == [("SC1.1", "unclear", ["W16"]), ("SC1.2", "gap", ["Novelty"])])
    # What formalisation finds (AGENTS.md 6.6, 2026-12-02): the section `## Paper issues`
    body = ("## Results\nx\n\n## Paper issues\n\n| Label | Type | Where | What | How handled |\n|---|---|---|---|---|\n"
            "| lem:a | missing hypothesis | paper | n ≥ 1 | E1 |\n| prop:b | degenerate case | formalisation | n = 0 | SC1 |\n"
            "| thm:c | typo | paper | x | y |\n\n## Quality pass\n| a | b | c |\n")
    ok("paper issues: rows, types, places; the next section is not read",
       S.paper_issues(body) == [("lem:a", "missing hypothesis", "paper"), ("prop:b", "degenerate case", "formalisation"),
                                ("thm:c", "other", "paper")])
    ok("paper issues: None. (even before a footer) is [], prose/bullets are malformed, absent is None",
       S.paper_issues("## Paper issues\nNone.\n\n---\n:robot: `opus`\n") == []
       and S.paper_issues("## Paper issues\n\n- lem:a: missing hypothesis\n") == "malformed"
       and S.paper_issues("## Paper issues\n\n| Label | Type | Where |\n|---|---|---|\n") == "malformed"
       and S.paper_issues("## Results\nx\n") is None)
    ok("paper issues: counted per Lean/garden PR (including fix-pr comments; fixtures have no section: unknown)",
       sum(q["paper_issues"]["prs"].values()) == q["paper_issues"]["prs"]["unknown"] > 0
       and set(q["paper_issues"]["prs"]) == {"none", "some", "malformed", "unknown"}
       and set(q["paper_issues"]["by_type"]) == {"paper", "formalisation", "unknown"})
    # fix-pr comment adding Paper issues overrides an initial "None." in the PR body, and garden PRs are counted
    q_fix = S.quality(
        [S.pr_record(pr(20, "prove", "P001-alpha", "P001: lem:a", "agent/prove-20", extra="\n\n## Paper issues\nNone.\n")),
         S.pr_record(pr(21, "garden", "P001", "Garden: P001", "agent/garden-21",
                        extra="\n\n## Paper issues\nI noticed a gap in lem:b\n"))],
        {20: S.trusted([comment("fix-pr", "Fixed.\n\n## Paper issues\n| lem:a | missing hypothesis | paper | n>=1 | E1 |\n", "2026-12-02T10:00:00Z")]),
         21: []})["paper_issues"]
    ok("paper issues: fix-pr comments and garden PRs counted; malformed never counted as none",
       q_fix["prs"] == {"none": 0, "some": 1, "malformed": 1, "unknown": 0}
       and q_fix["by_type"]["paper"]["missing hypothesis"] == 1)
    # The verdict check shared with scripts/agent.sh (lib.sh enforce_referee_verdict)
    acc = "".join("| SC1.%d | style | W%d | a | s | d | f |\n" % (k, k) for k in range(1, 6))
    ok("verdict-check: raised only, never lowered; fatal, blocking rows, style accumulation once (even if declared major)",
       S.enforce_verdict("Verdict: accept\n| SC1.1 | fatal | Novelty | a | s | d | f |\n", "referee-scope", "accept", True)[0] == "reject"
       and S.enforce_verdict("| PF1.1 | gap | Correctness | a | s | d | f |\n", "referee-proofs", "accept", True)[0] == "major"
       and S.enforce_verdict("| SC1.1 | style | W1 | a | s | d | f |\n", "referee-scope", "major", True) == ("major", "")
       and S.enforce_verdict(acc, "referee-scope", "accept", True)[0] == "major"
       and "style accumulation" in S.enforce_verdict(acc, "referee-scope", "accept", True)[1]
       and S.enforce_verdict(acc, "referee-scope", "major", True)[0] == "major"
       and "style accumulation" in S.enforce_verdict(acc, "referee-scope", "major", True)[1]
       and S.enforce_verdict(acc, "referee-scope", "major", False) == ("major", "")
       and S.enforce_verdict(acc, "referee-scope", "accept", False) == ("accept", "")
       and S.enforce_verdict(acc, "referee-proofs", "accept", True) == ("accept", "")
       and S.enforce_verdict("## Previous defects\n| SC1.1 | gap | Novelty | a | s | d | f |\n", "referee-scope", "accept", True) == ("accept", ""))
    ok("quality: rubric verdicts by rubric, in Tau Ceti's order",
       list(q["rubric_verdicts"]) == ["correctness", "reuse"]
       and q["rubric_verdicts"]["reuse"] == {"approve": 1, "request_changes": 0, "block": 1})
    lp = q["lean_prs"]
    ok("quality: fix rounds per Lean PR", len(lp) == 1 and lp[0]["pr"] == 3 and lp[0]["fix_rounds"] == 2
       and lp[0]["blocks"] == 1 and lp[0]["changes_requested"] == 1 and lp[0]["merged_by_the_loop"])
    ok("formalisation: frozen, proved, errata, corrections",
       f["frozen"] == 3 and f["proved"] == 2 and f["papers"][0]["errata_open"] == 1
       and f["papers"][0]["corrections_resolved"] == 1 and f["papers"][0]["status"] == "disputed")
    ok("formalisation: over time", f["timeline"]["P001"] == [["2026-11-17", 2, 0], ["2026-11-18", 2, 1]])
    ok("merge trailers: by role, and the owner's merges",
       d["merges"]["by_role"] == {"formalize-statements": 1, "write-paper": 1} and d["merges"]["by_the_owner"] == 1)
    ok("cost: every session once (events, a duplicate block, the report's task list), not another account's",
       c["sessions"] == 9 and d["nights"] == {"with_events": ["2026-11-16"], "from_reports_only": ["2026-11-14"]})
    ok("cost: by role", c["by_role"]["write-paper"]["usd"] == 10.5 and c["by_role"]["review-pr"]["fail"] == 1
       and c["by_role"]["review-pr"]["seconds"] == 30)
    n16, n14 = c["per_night"]["2026-11-16"], c["per_night"]["2026-11-14"]
    ok("cost: per night (events)", n16["usd"] == 20.25 and n16["merges"] == 1 and n16["idle_min"] == 20
       and n16["quota_wait_min"] == {"rate limit": 60} and n16["quota_cuts"] == 1 and n16["rate_limits"] == 1
       and n16["usage_start"] == 40 and n16["usage_end"] == 52 and n16["usage_max"] == 52 and n16["usage_points"] == 12)
    ok("cost: per night (report only; the day turns at midnight)", n14["sessions"] == 2 and n14["usd"] == 7.5
       and n14["merges"] is None and n14["usage_points"] == 10)
    pp = c["per_paper"]["P001"]
    ok("cost: per paper, writing vs reviews vs rubrics",
       pp["writing"]["usd"] == 21.0 and pp["reviews"]["usd"] == 3.75 and pp["rubrics"]["usd"] == 1.0)
    l3 = c["per_lean_pr"]["3"]
    ok("cost: per Lean PR", l3["writing"]["usd"] == 4.5 and l3["rubrics"]["usd"] == 1.0 and l3["paper"] == "P001")
    ok("cost: quota", c["quota"]["sessions_cut"] == 1 and c["quota"]["rate_limits"] == 1
       and c["quota"]["wait_min"] == {"rate limit": 60})
    ok("cost: dollars per weekly point", c["usd_per_weekly_point"] == round(27.75 / 22, 2))
    # ---- the extension of 2026-11-19: stages, contributors, models, Lean library, interest, efficiency,
    # literature, directions
    st = c["by_stage"]
    ok("stages: a review, rubric or fix round counts in the stage of its pull request",
       list(st) == list(S.STAGES) and st["writing"]["usd"] == 10.5 and st["refereeing"]["usd"] == 9.75
       and st["statements"]["usd"] == 5.5 and st["proofs"]["usd"] == 2.0 and st["other"]["sessions"] == 1
       and st["acceptance"]["merges"] == 2 and st["acceptance"]["sessions"] == 0)
    ms = c["milestones"]
    ok("stages: cost per paper to acceptance and to Lean verification",
       ms["P001"]["accepted_at"] == "2026-11-16 10:00:00" and ms["P001"]["usd_to_acceptance"] == 7.5
       and ms["P001"]["usd_total"] == 25.75 and ms["P001"]["usd_to_verification"] is None
       and ms["P002"]["verified_at"] == "2026-11-18 12:00:00" and ms["P002"]["usd_to_verification"] == 2.0)
    ok("models: by session, older events unrecorded",
       c["by_model"]["sonnet"] == {"sessions": 1, "seconds": 100, "usd": 2.0, "unpriced": 0, "estimated": 0,
                                   "tokens": {"in": 0, "cached": 0, "out": 0}}
       and c["by_model"]["unrecorded"]["sessions"] == 8)
    ok("models: the parser reads both forms", S.session("ok pr #1 (turns 2, 100s, $2, model opus)")[4] == "opus"
       and S.session("fail x (exit 1, 30s, model claude-opus-5-5)")[4] == "claude-opus-5-5"
       and S.session("ok pr #1 (turns 2, 100s, $2)")[3:] == (2.0, None))
    # ---- 2026-12-01: an unknown cost (pre-#139 Gemini, unlisted model, or no report) is never $0;
    # Gemini sessions with recorded transcript tokens are priced at API equivalent via API_PRICING.
    ok("cost: a session that ended without a report is unpriced", c["by_role"]["review-pr"]["unpriced"] == 1
       and c["per_night"]["2026-11-16"]["unpriced"] == 1 and c["unpriced"] == 1)
    gem = "ok verdict approve https://x (turns 15, 368s, $?, model gemini-4-neon-high, tokens in 265676 cached 1164812 out 16991, rev 123456789abc)"
    gem_cut = "skip deadline-cut (exit 124, 3600s, model gemini-4-neon-medium, tokens in 100000 cached 500000 out 10000, rev 123456789abc)"
    gem_old = "ok x (turns 1, 135s, $?, model gemini-4-neon)"
    gem_unk = "ok x (turns 5, 200s, $?, model gemini-9-future, tokens in 100000 cached 0 out 10000)"
    exp_gem_usd = (265676 * 3.00 + 1164812 * 0.15 + 16991 * 15.00) / 1_000_000.0
    exp_cut_usd = (100000 * 3.00 + 500000 * 0.15 + 10000 * 15.00) / 1_000_000.0
    ok("agy: parser reads tokens, rev, and estimates API-equivalent USD (including cut sessions)",
       S.session(gem)[1:] == (15, 368, None, "gemini-4-neon-high")
       and S.session_tokens(gem) == {"in": 265676, "cached": 1164812, "out": 16991}
       and S.session_rev(gem) == "123456789abc"
       and S.session_tokens(gem_cut) == {"in": 100000, "cached": 500000, "out": 10000}
       and S.session_rev(gem_cut) == "123456789abc"
       and S.session_tokens("ok pr #1 (turns 2, 100s, $2, model opus)") is None
       and abs(S.estimate_usd("gemini-4-neon-high", S.session_tokens(gem)) - exp_gem_usd) < 1e-9
       and abs(S.estimate_usd("gemini-4-carbon-high", {"in": 1_000_000, "cached": 0, "out": 0}, "2026-11-30 23:59:59") - 2.00) < 1e-9
       and abs(S.estimate_usd("gemini-4-carbon-high", {"in": 1_000_000, "cached": 0, "out": 0}, "2026-12-01 00:00:00") - 4.00) < 1e-9
       and abs(S.estimate_usd("gemini-4-argon", {"in": 1_000_000, "cached": 0, "out": 0}, "2026-11-30") - 2.00) < 1e-9
       and abs(S.estimate_usd("gemini-4-argon", {"in": 1_000_000, "cached": 0, "out": 0}, "2026-12-01") - 4.00) < 1e-9
       and S.estimate_usd("gemini-9-future", S.session_tokens(gem_unk)) is None
       and S.session(gem_old)[3] is None)
    gc = S.cost([("2026-12-01", "2026-12-01 10:00:00", "task", "review-pr", "7", gem, "events"),
                 ("2026-12-01", "2026-12-01 10:30:00", "task", "prove", "P001-a", gem_cut, "events"),
                 ("2026-12-01", "2026-12-01 10:45:00", "task", "review-pr", "7", gem_old, "events"),
                 ("2026-12-01", "2026-12-01 10:50:00", "task", "review-pr", "7", gem_unk, "events"),
                 ("2026-12-01", "2026-12-01 11:00:00", "task", "review-pr", "7",
                  "ok verdict approve https://x (turns 4, 100s, $1.5, model opus)", "events")], [], {}, {})
    ok("agy: priced Gemini sessions add API-equivalent USD; old/unlisted stay unpriced",
       gc["usd"] == round(1.5 + exp_gem_usd + exp_cut_usd, 2)
       and gc["unpriced"] == 2
       and gc["by_model"]["gemini-4-neon-high"]["unpriced"] == 0
       and gc["by_model"]["gemini-4-neon-high"]["usd"] == round(exp_gem_usd, 2)
       and gc["by_model"]["gemini-4-neon-high"]["tokens"]["in"] == 265676
       and gc["by_model"]["gemini-4-neon-medium"]["unpriced"] == 0
       and gc["by_model"]["gemini-4-neon-medium"]["usd"] == round(exp_cut_usd, 2)
       and gc["by_model"]["gemini-4-neon"]["unpriced"] == 1
       and gc["by_model"]["gemini-9-future"]["unpriced"] == 1)
    # ---- 2026-12-09: a session of a priced model with neither cost nor tokens (Gemini before
    # 2026-12-01) is estimated from its duration at the USD per second of the same model's priced
    # sessions, if there are at least ESTIMATE_MIN of them, and flagged; otherwise it stays unpriced.
    pr5 = [("2026-12-02", "2026-12-02 1%d:00:00" % i, "task", "review-pr", "7",
            "ok verdict approve https://x (turns 3, 100s, $?, model gemini-4-neon, tokens in 100000 cached 0 out 0)",
            "events") for i in range(S.ESTIMATE_MIN)]
    old = ("2026-11-30", "2026-11-30 18:00:00", "task", "prove", "P001-a",
           "ok pr #9 (turns 1, 300s, $?, model gemini-4-neon)", "events")
    unk = ("2026-11-30", "2026-11-30 19:00:00", "task", "prove", "P001-a",
           "ok pr #9 (turns 1, 300s, $?, model gemini-4-carbon)", "events")
    ec = S.cost(pr5 + [old, unk], [], {}, {})
    per_s = 0.3 / 100   # 100000 uncached input tokens of Neon at $3 per 1M, in 100 s
    ok("estimate: an old Gemini session gets its price family's tokens per second, priced, flagged",
       abs(ec["usd"] - round(S.ESTIMATE_MIN * 0.3 + 300 * per_s, 2)) < 1e-9
       and ec["unpriced"] == 1 and ec["estimated"]["sessions"] == 1
       and abs(ec["estimated"]["usd"] - round(300 * per_s, 2)) < 1e-9
       and ec["estimated"]["basis"] == {"gemini-4-neon": {"sessions": S.ESTIMATE_MIN, "hours": round(S.ESTIMATE_MIN * 100 / 3600, 1),
                                                          "tokens_per_hour": {"in": 3600000, "cached": 0, "out": 0}}}
       and ec["by_model"]["gemini-4-neon"]["estimated"] == 1 and ec["by_role"]["prove"]["estimated"] == 1
       and ec["per_night"]["2026-11-30"]["estimated"] == 1 and ec["per_night"]["2026-11-30"]["unpriced"] == 1
       and ec["by_model"]["gemini-4-carbon"]["unpriced"] == 1 and ec["by_model"]["gemini-4-carbon"]["estimated"] == 0)
    few = S.cost(pr5[:S.ESTIMATE_MIN - 1] + [old], [], {}, {})
    ok("estimate: too few priced sessions of the model, no estimate (unpriced, never $0)",
       few["unpriced"] == 1 and few["estimated"]["sessions"] == 0)
    nogem = S.cost([("2026-11-16", "2026-11-16 20:00:00", "task", "review-pr", "7",
                     "fail x (exit 1, 30s, model opus)", "events")]
                   + [("2026-11-16", "2026-11-16 2%d:00:00" % i, "task", "review-pr", "7",
                       "ok verdict approve https://x (turns 4, 100s, $1.5, model opus)", "events") for i in range(1, 7)],
                   [], {}, {})
    ok("estimate: never for a model without an API price (a Claude session without a report)",
       nogem["unpriced"] == 1 and nogem["estimated"]["sessions"] == 0)
    hi = [("2026-12-02", "2026-12-02 1%d:00:00" % i, "task", "review-pr", "7",
           "ok verdict approve https://x (turns 3, 100s, $?, model gemini-4-carbon-high, tokens in 100000 cached 0 out 0)",
           "events") for i in range(S.ESTIMATE_MIN)]
    oldc = ("2026-11-30", "2026-11-30 18:00:00", "task", "prove", "P001-a",
            "ok pr #9 (turns 1, 100s, $?, model gemini-4-carbon)", "events")
    dc = S.cost(hi + [oldc], [], {}, {})
    ok("estimate: priced at the session's own date (Carbon doubled on 2026-12-01), from its family's tokens",
       abs(dc["estimated"]["usd"] - 0.2) < 1e-9 and abs(dc["usd"] - round(S.ESTIMATE_MIN * 0.4 + 0.2, 2)) < 1e-9
       and dc["by_model"]["gemini-4-carbon"]["estimated"] == 1)
    log = os.path.join(t, "night.log")
    write(log, "2026-11-16 20:00:00 == session: write-paper BB, model opus, 14000s\n"
               "2026-11-16 21:30:00 == session: referee-scope 1, model sonnet, 3600s, PR #1 head abc\n")
    lines, _ = S.event_lines([ev])
    wm = S.with_models(lines, [log])
    ok("models: older task lines get theirs from the night's log (backfill)",
       any(x.endswith("(turns 10, 3600s, $10.5, model opus)") for x in wm)
       and any(x.endswith("(turns 5, 600s, $2.25, model sonnet)") for x in wm)
       and any(x.endswith("(turns 9, 1200s, $4)") for x in wm) and any(x.endswith("$2, model sonnet)") for x in wm))
    k = d["contributors"]
    ok("contributors: humans by GitHub login, the owner's papers, META human_authors",
       k["humans"] == {"owner": {"prs_merged": 1, "owner_papers": 1}, "alice": {"prs_merged": 1, "owner_papers": 0}}
       and k["human_authors"] == {"A. Owner": ["P001"]})
    ok("contributors: agents by role, pull requests by model",
       k["agents_by_role"]["write-paper"]["prs_opened"] == 2 and k["agents_by_role"]["write-paper"]["prs_merged"] == 1
       and k["agents_by_role"]["write-paper"]["usd"] == 10.5 and k["prs_by_model"] == {"opus": 3}
       and k["models"]["sonnet"]["sessions"] == 1)
    i = d["interest"]
    ok("interest: the score of the last scope report that gives one; distribution",
       [(x["paper"], x["score"]) for x in i["papers"]] == [("P001", 7), ("P002", None), ("P010", None)]
       and i["distribution"]["7"] == 1 and sum(i["distribution"].values()) == 1 and i["median"] == 7)
    ok("interest: the reason, shared with site.py",
       S.interest_from(S.trusted(c1))[:2] == (7, "A solid and useful result for the field, clearly new."))
    lean = d["lean"]
    ok("Lean library: one sample per day", [r["day"] for r in lean["series"]] == ["2026-11-16", "2026-11-17", "2026-11-18"]
       and lean["series"][0]["Incognita"]["files"] == 0)
    ok("Lean library: files, lines, theorems and lemmas, defs, deprecated aliases",
       lean["series"][1]["Incognita"] == {"files": 1, "lines": LEAN_A.count("\n"), "theorems": 2, "defs": 1, "deprecated": 1}
       and lean["series"][2]["Incognita"]["theorems"] == 3 and lean["series"][2]["Statements"]["theorems"] == 1)
    ok("Lean library: proof lengths now",
       lean["proofs"]["count"] == 3 and lean["proofs"]["buckets"]["1-5"] == 3 and lean["proofs"]["max"] == 3
       and lean["proofs"]["longest"][0]["name"] == "f_pos")
    z = d["size"]
    ok("size: lines of Lean, LaTeX and each part of the infrastructure per day",
       [r["day"] for r in z["series"]] == ["2026-11-16", "2026-11-17", "2026-11-18"]
       and z["series"][0] == {"day": "2026-11-16", "lean": 0, "latex": 3, "scripts": 0, "tests": 0, "rules": 0,
                              "infrastructure": 0, "papers": 2}
       and z["series"][2]["lean"] == LEAN_A.count("\n") + 3)
    ok("size: the part of each file",
       [S.size_part(p) for p in ("scripts/loop.sh", "scripts/test-loop.sh", "scripts/server/test-sandbox.sh",
                                 "tests/canaries/run.sh", ".github/workflows/ci.yml", "agents/roles/prove.md", "AGENTS.md",
                                 "scripts/Audit.lean", "papers/P001-a/paper.tex", "Statements/P001/a.lean")]
       == ["scripts", "tests", "tests", "tests", "scripts", "rules", "rules", "scripts", "latex", "lean"]
       and {S.size_part(p) for p in ("agents/rubrics/tauceti/a.md", "Statements/P001/a.lock", "papers/P001-a/DOSSIER.md",
                                     "literature/notes/A20.md", "catalogue/x.toml", "roadmaps/BB/ROADMAP.md")} == {None})
    ok("size: length of the functions, shell and Python",
       S.function_lengths("a.sh", "a() { echo x; }\nb() {  # note\n  c() { :; }\n  if x; then y; fi\n}\nz=1\nd() {\n}\ne() { s=\"$s\n\"; }\n")
       == [("a", 1), ("b", 4), ("d", 2), ("e", 2)]
       and S.function_lengths("a.py", "def f():\n    def g():\n        pass\n    return g\n\n\nclass A:\n    def m(self):\n        pass\n")
       == [("f", 4), ("m", 2)] and S.function_lengths("a.py", "def (") == [])
    ok("size: round ticks that cover the maximum",
       S.axis_ticks(185379) == [0, 50000, 100000, 150000, 200000] and S.axis_ticks(0) == [0, 1] and S.axis_ticks(4) == [0, 1, 2, 3, 4])
    ok("size: tick labels, in thousands from 10,000 on",
       [S.tick_label(v, 200000) for v in (0, 50000, 200000)] == ["0", "50k", "200k"]
       and [S.tick_label(v, 8000) for v in (0, 2000, 8000)] == ["0", "2,000", "8,000"]
       and all(v % 1000 == 0 for m in range(10000, 300000, 777) for v in S.axis_ticks(m) if S.axis_ticks(m)[-1] >= 10000))
    ef = d["efficiency"]
    ok("efficiency: open to merge by kind of pull request",
       ef["open_to_merge_hours"]["paper"]["median"] == 48.0 and ef["open_to_merge_hours"]["statements"]["median"] == 48.0
       and ef["open_to_merge_hours"]["human"] == {"count": 2, "median": 37.0, "mean": 37.0, "max": 72.0})
    ok("efficiency: duration of Build and check (other checks ignored)",
       ef["ci_minutes"]["paper"]["median"] == 12.0 and ef["ci_minutes"]["human"]["median"] == 30.0
       and ef["ci_minutes_all"]["count"] == 2)
    ok("efficiency: failed and skipped tasks",
       ef["tasks"]["fail"] == 1 and ef["tasks"]["fail_by_role"] == {"review-pr": 1}
       and ef["tasks"]["skip_reasons"] == {"quota-cut": 1} and ef["tasks"]["parked"] == [])
    lit = d["literature"]
    ok("literature: references, source notes, (to be checked)",
       lit["references"] == 2 and lit["source_notes"] == 1 and lit["to_be_checked"]["lean"]["occurrences"] == 1
       and lit["to_be_checked"]["papers"]["files"] == {"papers/P001-alpha/paper.tex": 1})
    ok("directions: total, open, taken, done, dropped",
       d["directions"] == {"BB": {"total": 4, "open": 1, "taken": 1, "done": 1, "dropped": 1}})
    shown = S.html_site(d)
    ok("site: the figure of the size has the lines of Lean, the papers and the infrastructure",
       all(">%s</text>" % x in shown["size"] for x in ("Lean", "Papers", "Infrastructure")) and "LaTeX" not in shown["size"]
       and "<title>2026-11-16: 2 papers</title>" in shown["size"])
    ok("site: the numbers, with the cost at API prices and the papers it leaves out",
       "results proved in Lean out of" in shown["numbers"] and "The referees kept 4 of the open questions" in shown["numbers"]
       and "sessions of the loop would have cost about $" in shown["numbers"] and 'href="stats.json"' in shown["numbers"])
    dg = dict(d, cost=dict(d["cost"], unpriced=2, estimated=dict(d["cost"]["estimated"], sessions=25)))
    ok("site: the cost says what is estimated and what it leaves out", "at API prices, 25 of them estimated from similar "
       "sessions, 2 without a known cost left out (" in S.html_site(dg)["numbers"])
    ok("json: serialisable", bool(json.dumps(d)))

    # ---- without a token: the repository's metrics only
    d0 = S.collect(repo, None)
    ok("no token: GitHub marked unavailable, the repository still read",
       not d0["github"]["available"] and "token" in d0["github"]["reason"] and d0["production"] is None
       and d0["cost"] is None and d0["formalisation"]["frozen"] == 3 and d0["lean"]["proofs"]["count"] == 3
       and d0["literature"]["references"] == 2 and d0["directions"]["BB"]["taken"] is None
       and d0["efficiency"] is None and d0["interest"] is None)
    ok("no token: the numbers leave the cost out", "$" not in S.html_site(d0)["numbers"]
       and "results proved in Lean" in S.html_site(d0)["numbers"])
    # ---- GitHub failing in the middle: unavailable, never half-read
    os.remove(os.path.join(fx, "pulls.json"))
    d1 = S.collect(repo, fx)
    ok("GitHub failing: unavailable", not d1["github"]["available"] and d1["quality"] is None)

    # ---- Lean progress in results of the paper (owner, 2026-12-04; P003 was shown 100 % for 10 of its
    # 17 results frozen, its 21 frozen statements all proved). A repository of its own: 2 results, 3
    # frozen statements all proved, all parts of thm:a; and a paper with no result.
    res = os.path.join(t, "res")
    os.makedirs(res)
    sh(res, "init", "-q", "-b", "main")
    write(os.path.join(res, "papers/P001-alpha/META.toml"), 'roadmap = "BB"\nkind = "internal"\nversion = 1\n')
    write(os.path.join(res, "papers/P001-alpha/paper.tex"), "\\title{P001-alpha}\n"
          "\\begin{theorem}\\label{thm:a} A. \\end{theorem}\n\\begin{lemma}\\label{lem:b} B. \\end{lemma}\n")
    write(os.path.join(res, "papers/P002-beta/META.toml"), 'roadmap = "BB"\nkind = "definitions"\nversion = 1\n')
    write(os.path.join(res, "papers/P002-beta/paper.tex"), "\\title{P002-beta}\n")
    for n, part in (("s1", "i"), ("s2", "ii"), ("s3", "iii")):
        write(os.path.join(res, "Statements/P001/%s.lock" % n), "x\n")
        write(os.path.join(res, "Statements/P001/%s.lean" % n), "/-- [INC-P001, Theorem `thm:a`(%s)] S. -/\n"
              "theorem Incognita.Statements.P001.%s : True := by\n  sorry\n" % (part, n))
        write(os.path.join(res, "catalogue/results/P001-%s.toml" % n), 'paper = "P001-alpha"\nstatus = "proved"\n')
    sh(res, "add", "-A")
    sh(res, "commit", "-qm", "P001 and P002 (#1)")
    dr = S.collect(res, None)
    xr = {x["paper"]: x for x in dr["formalisation"]["papers"]}
    a = xr["P001"]
    ok("Lean progress: results proved, frozen and required, statements apart (stats.json)",
       (a.get("results_proved"), a["covered"], a["required"], a["proved"], a["frozen"]) == (1, 1, 2, 3, 3))

    # ---- The site in two pages (owner, 2026-12-27): the home page (the system, the table of the papers) and How
    # it works. The text is the owner's (docs/site/), the script fills in the figures, the table and the numbers.
    # Offline: no token, no interest. (`import site` is the standard module.)
    here = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    spec = importlib.util.spec_from_file_location("incognita_site", os.path.join(here, "scripts", "site.py"))
    W = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(W)
    W.TOKEN = W.S.TOKEN = ""
    W.interest = lambda pr: (None, None)
    texts = {n: open(os.path.join(here, "docs", "site", n), encoding="utf-8").read()
             for n in ("home.html", "how-it-works.html", "cycle.svg", "contact.html")}
    for n, x in texts.items():
        write(os.path.join(res, "docs/site", n), x)
    pdfs, out = os.path.join(t, "pdfs"), os.path.join(t, "site")
    for n in ("P001-alpha.pdf", "P001-alpha-blueprint.pdf"):
        write(os.path.join(pdfs, n), "pdf\n")
    W.main(["--repo", res, "--out", out, "--pdfs", pdfs])
    home, hw, old, sm = (open(os.path.join(out, n), encoding="utf-8").read()
                         for n in ("index.html", "how-it-works.html", "stats.html", "sitemap.xml"))
    navs = [re.sub(r"</?b>|<a href=\"[^\"]*\">|</a>", "", re.search(r'<nav class="nav">.*?</nav>', x, re.S).group(0))
            for x in (home, hw)]
    ok("site: two pages with the same navigation", navs[0] == navs[1]
       and all(x in navs[0] for x in ("Home", "Papers", "How it works", "Contact")))
    ok("site: every name of the texts is filled in", "{{" not in home + hw)
    ok("site: every link inside the site leads somewhere", not [
        (a, b) for page in (home, hw) for a, b in re.findall(r'href="([\w.-]*)(?:#([\w-]+))?"', page)
        if (a and not os.path.exists(os.path.join(out, a)))
        or (b and 'id="%s"' % b not in {"": page, "index.html": home, "how-it-works.html": hw}.get(a, ""))])
    rows = {m.group(1): m.group(0) for m in re.finditer(r"<tr><td.*?<b>(P\d{3})</b>.*?</tr>", home)}
    ok("site: the table counts results, not frozen statements; its title opens the PDF",
       list(rows) == ["P002", "P001"] and "width:50.0%" in rows["P001"] and ">1/2</span>" in rows["P001"]
       and 'class="tl" title="P001-alpha" href="P001.pdf">P001-alpha</a>' in rows["P001"] and rows["P001"].count('href="P001.pdf"') == 2
       and 'href="P001-blueprint.pdf"' in rows["P001"])
    ok("site: a setting paper without results, a paper without PDF",
       "no results" in rows["P002"] and "setting</span>" in rows["P002"] and "href=" not in rows["P002"])
    ok("site: what is left to prove", "<b>1 result left to prove</b> of 2: 1 in P001." in home)
    ok("site: only the paper of level 2 or more counts as verified", "\n0 verified in Lean." in home)
    ok("site: canonical address, file of Google Search Console, blueprint in the sitemap",
       all('<link rel="canonical" href="%s">' % (W.BASE + n) in x for n, x in (("", home), ("how-it-works.html", hw)))
       and os.path.exists(os.path.join(out, W.GOOGLE_VERIFICATION)) and "P001-blueprint.pdf</loc>" in sm)
    # One row at a time: a title to escape, a score, a disputed and a withdrawn paper.
    ps, certs = W.C.certify(W.C.Tree(res))
    p1, c1 = next(p for p in ps if p.prefix == "P001"), certs["P001"]
    p1.tex = '\\title{A <b> & "c"}'
    x = W.row(p1, c1, "P001.pdf", None, 7, "https://x/r?a=1&b=2")
    ok("site: a title is escaped; the score opens the report", ">A &lt;b&gt; &amp; &quot;c&quot;</a>" in x and "A <b>" not in x
       and '<a href="https://x/r?a=1&amp;b=2" title="the referee\'s report">7/10</a>' in x)
    c1.status, c1.level, c1.disputed_why = "disputed", 0, ["errata E1"]
    x = W.row(p1, c1, None, None, None, None)
    ok("site: a disputed paper says so, and why", "0 · disputed" in x and 'title="errata E1"' in x)
    c1.status = "withdrawn"
    ok("site: a withdrawn paper is not left to prove", W.left_to_prove(certs) == "Every result is proved in Lean.")
    write(os.path.join(t, "audit.txt"), "P001 s1 open\n")
    W.main(["--repo", res, "--out", os.path.join(t, "site3"), "--audit", os.path.join(t, "audit.txt")])
    ok("site: the statuses of the audit (--audit) win over the markers",
       ">0/2</span>" in open(os.path.join(t, "site3", "index.html"), encoding="utf-8").read())
    ok("site: titles as plain text", W.plain(r"$x^2/\mathcal K_{\inf}$ for every $x\ge1$, one $\log\log T$")
       == "x^2/K_inf for every x≥1, one loglog T")
    # (The figure of the size needs two days of commits: tested on html_site above.)
    ok("site: the cycle on both pages, the layers on How it works", (home.count("<svg "), hw.count("<svg ")) == (1, 2))
    ok("site: the former page of statistics leads to How it works, and is not in the sitemap",
       "url=how-it-works.html#size" in old and "stats.html" not in sm and "how-it-works.html</loc>" in sm and "P001.pdf</loc>" in sm
       and os.path.exists(os.path.join(out, "stats.json")))
    page_text = re.sub(r"<[^>]+>", " ", texts["home.html"] + texts["how-it-works.html"]).lower()
    banned = ("subscription", "quota", "weekly", "server", "hetzner", "tauceti", "$", "dollar", "adrien", "prevost ")
    ok("site: the texts publish no cost, quota or server; the name of the owner is in the contact only",
       not [w for w in banned if w in page_text])

    def collect(*a, **k):
        raise RuntimeError("no statistics")
    keep, W.S.collect = W.S.collect, collect
    W.main(["--repo", res, "--out", os.path.join(t, "site2")])
    W.S.collect = keep
    ok("site: without the statistics, both pages are still built",
       "could not be computed" in open(os.path.join(t, "site2", "how-it-works.html"), encoding="utf-8").read()
       and "P001" in open(os.path.join(t, "site2", "index.html"), encoding="utf-8").read())

# ---- a crossed night (owner, 2026-12-18): one usage line per CLI in the report; the dollars per
# point of Claude's weekly usage count Claude's sessions and Claude's points only (Gemini's review of #383).
crossed = ("# Night report 2026-12-20\n\n2026-12-20 21:00 → 2026-12-21 05:00 (server time). Stopped: deadline.\n\n"
           "Weekly usage of the subscription (Google Antigravity, agy /usage): 30 % at the start, 70 % at the end; cap none.\n\n"
           "Weekly usage of the subscription (claude.ai, Settings, Usage): 40 % at the start, 50 % at the end; cap none.\n\n")
rc = S.parse_report(crossed)
ok("report of a crossed night: Claude's usage line is read", rc["usage_start"] == 40 and rc["usage_end"] == 50 and rc["usage_cli"] == "claude")
rg = S.parse_report(crossed.split("\n\nWeekly usage of the subscription (claude.ai")[0] + "\n")
ok("report of a Gemini night: its only line, marked agy", rg["usage_start"] == 30 and rg["usage_cli"] == "agy")
ev_x = [("2026-12-20", "2026-12-20 21:05:00", "task", "write-paper", "BB", "ok pr #1 (turns 10, 3600s, $20, model opus)", "events"),
        ("2026-12-20", "2026-12-20 22:05:00", "task", "referee-scope", "1", "ok verdict major (turns 5, 900s, $30, model gemini-4-neon)", "events")]
cx = S.cost(ev_x, [rc], {}, {})
ok("crossed night: Claude's dollars per point of Claude's usage", cx["per_night"]["2026-12-20"]["usd_claude"] == 20
   and cx["usd_per_weekly_point"] == 2.0)
cg = S.cost([e[:5] + (e[5].replace("opus", "gemini-4-neon"),) + e[6:] for e in ev_x], [rg], {}, {})
ok("Gemini night: no dollars per point of Claude's usage", cg["usd_per_weekly_point"] is None)

print("%d failure(s)" % fails)
sys.exit(1 if fails else 0)
