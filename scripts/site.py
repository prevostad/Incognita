#!/usr/bin/env python3
"""The public page of the accepted papers (GitHub Pages): one card per paper on main, with its
three stages of verification (refereeing, Lean, gardening), its interest score and its PDF.

Usage: python3 scripts/site.py --out <dir> [--pdfs <dir>] [--audit <file>]
  --pdfs: the compiled PDFs, named <paper directory>.pdf (the reader build, copied to
          <out>/<prefix>.pdf, link "PDF") and <paper directory>-blueprint.pdf (the blueprint build,
          copied to <out>/<prefix>-blueprint.pdf, link "Blueprint (with dependencies)").
The verification comes from scripts/certify.py (the audit's statuses with --audit, as the workflow
Site passes them, else the proof markers of catalogue/results/; the merge
trailers and catalogue/garden.md), as in the PDFs, which print the same certification line. The
interest score is read from the last scope report on the pull request that added the paper (trusted:
written by INCOGNITA_OWNER with the loop's marker), through the GitHub API (GH_TOKEN or
GITHUB_TOKEN); without network it is shown as unknown. Written by Claude for the owner, 2026-11-15.

Since 2026-11-30 (owner request): the setting papers are listed again, in a section of their own; the page
has a search box (title, abstract, keywords of META.toml, roadmap, items) and filters by roadmap (with its
sub-roadmaps), domain, interest and verification, all done in the page without a server; and a tree
domain > roadmap > sub-roadmap (the `| Parent |` line of a roadmap, roadmaps/README.md).

The page stats.html (also stats.json) shows the statistics of the loop: production, quality,
formalisation and cost, from scripts/stats.py (GitHub and the repository only; owner request of
2026-11-19). The page how-it-works.html explains the system: its text and figures are the owner's file
docs/site/how-it-works.html, which this script only wraps (owner, 2026-12-07); it holds the one
definition of the levels, the origins and the interest scale, and the other pages link to it. The three
pages share one navigation (nav). A failure of either page never stops the main page.
"""
import argparse
import datetime
import html
import json
import os
import re
import shutil
import subprocess
import sys
import urllib.request

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import certify as C  # noqa: E402
import stats as S  # noqa: E402

REPO = os.environ.get("GITHUB_REPOSITORY", "prevostad/Incognita")
OWNER = os.environ.get("INCOGNITA_OWNER", REPO.split("/")[0])
TOKEN = os.environ.get("GH_TOKEN") or os.environ.get("GITHUB_TOKEN") or ""
# The public address of the page (GitHub Pages of the repository), for the sitemap and the canonical link.
BASE = "https://%s.github.io/%s/" % (REPO.split("/")[0], REPO.split("/")[1])
# Google Search Console ownership file of BASE: keep it, or the property loses its verified status.
GOOGLE_VERIFICATION = "google52ce3608d385a771.html"
TITLE = "Incognita: bandit research by AI agents, verified in Lean"
DESCRIPTION = ("Mathematical research on multi-armed bandits written and refereed by AI agents, then verified "
               "in Lean 4: the accepted papers, their PDFs, their verification level and their interest.")


def git(repo, *args):
    r = subprocess.run(["git", "-C", repo, *args], capture_output=True, text=True)
    return r.stdout if r.returncode == 0 else ""


def added_by_pr(repo, d):
    """The pull request that added papers/<d>/ (the squash or merge title ends with (#N))."""
    out = git(repo, "log", "--diff-filter=A", "--format=%s", "--", "papers/%s/META.toml" % d)
    for line in reversed(out.splitlines()):
        m = re.search(r"\(#(\d+)\)\s*$", line)
        if m:
            return int(m.group(1))
    out = git(repo, "log", "--format=%s", "--", "papers/%s/paper.tex" % d)
    for line in out.splitlines():
        m = re.search(r"\(#(\d+)\)\s*$", line)
        if m:
            return int(m.group(1))
    return None


def api(path):
    req = urllib.request.Request("https://api.github.com/" + path,
                                 headers={"Accept": "application/vnd.github+json",
                                          "User-Agent": "incognita-site"})
    if TOKEN:
        req.add_header("Authorization", "Bearer " + TOKEN)
    with urllib.request.urlopen(req, timeout=30) as r:
        return json.load(r)


def interest(pr):
    """(score out of 10, one-line reason, report URL) from the last trusted scope report, or Nones."""
    if not pr:
        return None, None, None
    try:
        comments = []
        page = 1
        while True:
            batch = api("repos/%s/issues/%d/comments?per_page=100&page=%d" % (REPO, pr, page))
            comments += batch
            if len(batch) < 100:
                break
            page += 1
    except Exception as e:  # no network, rate limit: shown as unknown
        print("warning: comments of #%s: %s" % (pr, e), file=sys.stderr)
        return None, None, None
    # The last report gives the score, the last substantive one the reason (shared with stats.py).
    return S.interest_from(S.trusted(comments))


def first_sentence(s, n=320):
    s = s or ""
    m = re.match(r"(.+?[.!?])(\s|$)", s)
    s = m.group(1) if m else s
    return s if len(s) <= n else s[: n - 1] + "…"


def abstract_of(tex):
    """The abstract of paper.tex as plain text with its $...$ math kept for KaTeX (search and display)."""
    t = C.strip_comments(tex or "")
    m = re.search(r"\\begin\{abstract\}(.*?)\\end\{abstract\}", t, re.S)
    if not m:
        return ""
    s = m.group(1)
    s = re.sub(r"\\(cite[tp]?|ref|eqref|label|uses|lean|leanok|leanpartiel)\*?(\[[^\]]*\])*\{[^{}]*\}", "", s)
    s = re.sub(r"\\sy\{[^{}]*\}\{((?:[^{}]|\{[^{}]*\})*)\}", r"\1", s)     # links to definitions: their text
    for _ in range(3):   # unwrap \emph{...}, \textbf{...}, and the like
        s = re.sub(r"\\(emph|textit|textbf|textrm|textsc|texttt|textsf|mathrm|text)\{((?:[^{}]|\{[^{}]*\})*)\}",
                   lambda k: k.group(2) if k.group(1) not in ("mathrm", "text") else k.group(0), s)
    s = s.replace("~", " ").replace("\\\\", " ").replace("\\(", "$").replace("\\)", "$")
    s = re.sub(r"\\(dt|hypertarget)\{[^{}]*\}(\{\})?", "", s)
    return re.sub(r"\s+", " ", s).strip()


def roadmap_tree(tree):
    """{name: (domain, parent)} of the roadmaps; the parent serves navigation only (roadmaps/README.md)."""
    out = {}
    for r in tree.ls("roadmaps"):
        text = tree.read("roadmaps/%s/ROADMAP.md" % r)
        if text is not None:
            out[r] = (C.roadmap_domain(text) or "other", C.roadmap_parent(text))
    return out


def ancestors(rmaps, r):
    """The roadmap and its parents, from the roadmap up."""
    out = []
    while r and r not in out:
        out.append(r)
        r = rmaps.get(r, (None, None))[1]
    return out


def stage_key(c):
    if c.status in ("disputed", "withdrawn"):
        return c.status
    if c.verified:
        return "verified"
    return "formalising" if c.frozen else "refereed"


def stages(c):
    """The three stages, each (state, HTML): state in done, partial, todo, bad."""
    if c.status == "withdrawn":
        return [("bad", "Withdrawn by the owner"), ("todo", "-"), ("todo", "-")]
    review = ("done", "Accepted by two AI referees" if c.referees == "both referees"
              else "Merged by the owner")
    # The bar of the Statistics page, in results of the paper (owner, 2026-12-04); counts only, without
    # the list of the results not frozen yet (owner, 2026-12-07).
    prog = S.lean_progress(len(c.required), len(c.required) - len(c.missing), len(C.proved_results(c)))
    if c.verified:
        lean = ("done", prog)
    elif c.frozen:
        lean = ("partial", prog)
    else:
        lean = ("todo", prog)
    if c.recheck_failed:
        garden = ("bad", "Last re-check failed")
    elif c.proved and c.changed:
        garden = ("partial", "Text changed since the Lean was checked: to compare again")
    elif c.rechecks and not c.verified:
        # Re-checks made while only part of the paper was frozen (before 2026-12-01): kept, not a level.
        garden = ("partial", "Re-checked %d time%s, on the part already in Lean"
                  % (len(c.rechecks), "" if len(c.rechecks) == 1 else "s"))
    elif c.verified and c.level3_missing:
        garden = ("partial" if c.rechecks else "todo", "Still to check: " + ", ".join(
            {"back-translation": "statements against the paper", "coverage": "no claim missing",
             "numerical": "numerical claims"}[t] for t in c.level3_missing))
    elif c.rechecks:
        garden = ("done", "Re-verified %d time%s" % (len(c.rechecks), "" if len(c.rechecks) == 1 else "s"))
    else:
        garden = ("todo", "Not re-verified yet")
    return [review, lean, garden]


CSS = """
:root{--bg:#fbfaf7;--fg:#1d1d1f;--muted:#5f6368;--card:#fff;--line:#e3e1db;--ok:#1a7f37;--part:#9a6700;
--todo:#8c8c8c;--bad:#cf222e;--link:#0b57d0;--accent:#205ca4;--human:#b0481e;--soft:#f3f1eb;
--s1:#257de0;--s2:#f47230;--s3:#00b894}
@media (prefers-color-scheme:dark){:root{--bg:#141414;--fg:#ececec;--muted:#a0a0a0;--card:#1e1e1e;
--line:#333;--ok:#3fb950;--part:#d29922;--todo:#7d7d7d;--bad:#f85149;--link:#8ab4f8;--accent:#6ca0dc;--human:#e0865c;--soft:#252525;
--s1:#338ced;--s2:#e76624;--s3:#00a888}}
*{box-sizing:border-box}body{margin:0;background:var(--bg);color:var(--fg);
font:16px/1.5 system-ui,-apple-system,"Segoe UI",sans-serif}
main{max-width:980px;margin:0 auto;padding:32px 16px 64px}h1{font-size:1.7rem;margin:0 0 4px}
.sub{color:var(--muted);margin:0 0 20px}a{color:var(--link)}
.card{background:var(--card);border:1px solid var(--line);border-radius:10px;padding:18px 20px;margin:0 0 16px}
.head{display:flex;gap:12px;align-items:baseline;justify-content:space-between;flex-wrap:wrap}
.id{font-family:ui-monospace,Consolas,monospace;color:var(--muted);font-size:.9rem}
h2{font-size:1.2rem;margin:4px 0 8px;line-height:1.35}.meta{color:var(--muted);font-size:.92rem;margin:0 0 12px}
.stages{display:grid;grid-template-columns:repeat(3,1fr);gap:8px;margin:0 0 12px}
.stage{border:1px solid var(--line);border-radius:8px;padding:8px 10px;font-size:.9rem}
.stage b{display:block;font-size:.78rem;text-transform:uppercase;letter-spacing:.04em;color:var(--muted)}
.done{border-left:4px solid var(--ok)}.partial{border-left:4px solid var(--part)}
.todo{border-left:4px solid var(--todo)}.bad{border-left:4px solid var(--bad)}
.mark{font-weight:600}.done .mark{color:var(--ok)}.partial .mark{color:var(--part)}.todo .mark{color:var(--todo)}.bad .mark{color:var(--bad)}
.interest{display:flex;gap:12px;align-items:flex-start;margin:0 0 12px;font-size:.92rem}
.score{font-weight:700;font-size:1.25rem;white-space:nowrap}.reason{color:var(--muted)}
.warn{color:var(--bad);font-weight:600;margin:0 0 10px}.links a{margin-right:16px}
footer{color:var(--muted);font-size:.85rem;margin-top:32px}
.nav{display:flex;flex-wrap:wrap;gap:6px 14px;margin:0 0 22px;padding:10px 14px;background:var(--card);
border:1px solid var(--line);border-radius:8px;font-size:.92rem}
h3{font-size:1.02rem;margin:18px 0 6px}section{margin:0 0 32px}
.scroll{overflow-x:auto;margin:0 0 12px}table{border-collapse:collapse;font-size:.87rem;min-width:60%;width:100%}
th,td{border-bottom:1px solid var(--line);padding:5px 8px;text-align:left;vertical-align:top;white-space:nowrap}
td.wrap{white-space:normal;max-width:340px}
th{color:var(--muted);font-weight:600}.n{text-align:right;font-variant-numeric:tabular-nums}
.bar{display:inline-block;height:10px;background:var(--ok);border-radius:2px;vertical-align:middle}
.kpis{display:grid;grid-template-columns:repeat(auto-fit,minmax(145px,1fr));gap:10px;margin:0 0 20px}
.kpi{background:var(--card);border:1px solid var(--line);border-radius:10px;padding:12px 14px}
.kpi .k-label{font-size:.76rem;text-transform:uppercase;letter-spacing:.04em;color:var(--muted);font-weight:600}
.kpi .k-val{font-size:1.45rem;font-weight:700;line-height:1.2;margin:4px 0 2px;font-variant-numeric:tabular-nums}
.kpi .k-sub{font-size:.8rem;color:var(--muted);line-height:1.3}
.legend-box{background:var(--soft);border:1px solid var(--line);border-radius:8px;padding:10px 14px;margin:0 0 22px;font-size:.86rem;color:var(--muted)}
.legend-box b{color:var(--fg)}
.fig-card{background:var(--card);border:1px solid var(--line);border-radius:10px;padding:14px 16px;margin:0 0 18px}
.fig-card svg{display:block;width:100%;height:auto}
.fig-card .hit{fill:transparent}.fig-card .hit:hover{fill:var(--fg);fill-opacity:.08}
.fig-card.wide{overflow-x:auto}.fig-card.wide svg{min-width:640px}
.fig-cap{font-size:.83rem;color:var(--muted);margin:8px 0 0}
.charts-grid{display:grid;grid-template-columns:repeat(auto-fit,minmax(380px,1fr));gap:14px;margin:0 0 16px}
.pill{display:inline-block;font-size:.76rem;font-weight:600;padding:1px 7px;border-radius:999px;border:1px solid var(--line);background:var(--soft)}
.pill-a{border-color:var(--ok);color:var(--ok)}.pill-b{border-color:var(--accent);color:var(--accent)}.pill-c{border-color:var(--human);color:var(--human)}
.pill-ok{border-color:var(--ok);color:var(--ok)}.pill-warn{border-color:var(--part);color:var(--part)}.pill-bad{border-color:var(--bad);color:var(--bad)}
.prog{display:inline-flex;width:110px;height:10px;border-radius:5px;overflow:hidden;background:var(--line);vertical-align:middle;margin-right:6px}
.prog .p-done{background:var(--ok)}.prog .p-part{background:var(--part)}
details.fold{background:var(--card);border:1px solid var(--line);border-radius:8px;padding:10px 14px;margin:10px 0 14px}
details.fold>summary{font-weight:600;color:var(--fg);cursor:pointer;list-style:none}
details.fold>summary::-webkit-details-marker{display:none}
details.fold>summary::before{content:"▸ ";color:var(--muted)}
details.fold[open]>summary::before{content:"▾ "}
details.fold[open]>summary{margin-bottom:10px}
.filters{display:flex;flex-wrap:wrap;gap:8px 12px;align-items:center;margin:0 0 12px}
.filters input[type=search]{flex:1 1 260px;min-width:0;padding:8px 10px;border:1px solid var(--line);border-radius:8px;
background:var(--card);color:var(--fg);font:inherit}
.filters select{padding:6px 8px;border:1px solid var(--line);border-radius:8px;background:var(--card);color:var(--fg);font:inherit}
.count{color:var(--muted);font-size:.9rem;margin:0 0 16px}
.tree{font-size:.92rem;margin:0 0 20px}.tree ul{margin:2px 0 2px 18px;padding:0}.tree li{list-style:none}
.tree a{cursor:pointer}.badge{border:1px solid var(--line);border-radius:6px;padding:0 6px}
.kw{margin:0 0 10px}.tag{display:inline-block;font-size:.8rem;border:1px solid var(--line);border-radius:12px;
padding:0 8px;margin:0 6px 4px 0;color:var(--muted)}details{margin:0 0 12px;font-size:.93rem}
summary{cursor:pointer;color:var(--link)}
@media (max-width:640px){.stages,.charts-grid{grid-template-columns:1fr}}
"""


# The three pages of the site, in the order of the navigation.
PAGES = [("index.html", "Papers"), ("how-it-works.html", "How it works"), ("stats.html", "Statistics")]


def nav(active):
    """The navigation bar shared by the three pages; `active` is the file name of the current page."""
    return '<nav class="nav">%s</nav>' % " ".join(
        '<b>%s</b>' % html.escape(t) if f == active else '<a href="%s">%s</a>' % (f, html.escape(t))
        for f, t in PAGES)


def shell(path, title, description, body, head="", script=""):
    """A whole page of the site: head (title, description, canonical link, the CSS), then the navigation
    and body in <main>."""
    e = html.escape
    url = BASE + ("" if path == "index.html" else path)
    return """<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>%s</title><meta name="description" content="%s">
<link rel="canonical" href="%s"><meta property="og:type" content="website"><meta property="og:url" content="%s">
<meta property="og:title" content="%s"><meta property="og:description" content="%s">
%s<style>%s</style></head><body><main>
%s
%s
</main>%s</body></html>
""" % (e(title), e(description), url, url, e(title), e(description), head, CSS, nav(path), body,
       "\n<script>%s</script>\n" % script if script else "")


def card(p, c, pdf, score, reason, url, pr, blueprint=None, rmaps=None):
    e = html.escape
    rmaps = rmaps or {}
    authors = p.human_authors if isinstance(p.human_authors, list) and p.human_authors else p.authors
    who = ", ".join(a for a in authors if isinstance(a, str))
    if p.human_authors and p.authors:
        who += " (revised by %s)" % ", ".join(a for a in p.authors if isinstance(a, str))
    title = re.sub(r"\s+", " ", re.sub(r"\\\\(\[[^\]]*\])?", " ", p.title))
    abstract = abstract_of(p.tex)
    keywords = [k for k in (p.keywords if isinstance(p.keywords, list) else []) if isinstance(k, str)]
    chain = ancestors(rmaps, p.roadmap)
    domain = rmaps.get(p.roadmap, ("other", None))[0]
    search = " ".join([p.prefix, title, abstract, " ".join(keywords), " ".join(chain), domain, who,
                       " ".join(map(str, p.directions))]).lower()
    attrs = ('data-kind="%s" data-roadmaps="%s" data-domain="%s" data-score="%s" data-stage="%s" '
             'data-num="%s" data-text="%s"'
             % (e(p.kind), e(" ".join(chain)), e(domain), "" if score is None else score, stage_key(c),
                e(p.num), e(search)))
    place = " › ".join(reversed(chain)) or "-"
    badge = ' · <span class="badge">setting paper</span>' if p.kind == "definitions" else ""
    out = ['<article class="card" %s>' % attrs,
           '<div class="head"><span class="id">%s · version %d · %s%s</span></div>'
           % (e(p.prefix), p.version, e(place), badge),
           "<h2>%s</h2>" % e(title),
           '<p class="meta">%s · items %s</p>' % (e(who or "unknown"), e(", ".join(map(str, p.directions)) or "-"))]
    if keywords:
        out.append('<p class="kw">%s</p>' % " ".join('<span class="tag">%s</span>' % e(k) for k in keywords))
    if abstract:
        out.append("<details><summary>Abstract</summary><p>%s</p></details>" % e(abstract, quote=False))
    if c.status in ("disputed", "withdrawn"):
        out.append('<p class="warn">%s: %s</p>' % (e(c.status.capitalize()), e("; ".join(c.disputed_why) or "withdrawn.md")))
    if c.capped and c.status not in ("disputed", "withdrawn"):
        deps = {}
        for d in c.conditional:   # one entry per result used: list each paper once, with the count
            deps[d[0]] = deps.get(d[0], 0) + 1
        out.append('<p class="warn">Conditional: depends on papers not verified at its level (%s).</p>'
                   % e(", ".join("%s, %d result%s used" % (k, v, "" if v == 1 else "s") for k, v in deps.items())))
    names = ["1 · Refereeing", "2 · Lean", "3 · Gardening"]
    signs = {"done": "✓", "partial": "◐", "todo": "–", "bad": "✗"}
    out.append('<div class="stages">')
    for name, (state, text) in zip(names, stages(c)):   # text: HTML (the Lean bar)
        out.append('<div class="stage %s"><b>%s</b><span class="mark">%s</span> %s</div>'
                   % (state, e(name), signs[state], text))
    out.append("</div>")
    if score is not None:
        out.append('<div class="interest"><span class="score">%d/10</span><span class="reason">'
                   'Interest (scope referee). %s %s</span></div>'
                   % (score, e(first_sentence(reason)), '<a href="%s">Report</a>' % e(url) if url else ""))
    else:
        out.append('<div class="interest"><span class="score">–/10</span><span class="reason">'
                   'Interest: no scope report found.</span></div>')
    links = []
    if pdf:
        links.append('<a href="%s">PDF</a>' % e(pdf))
    if blueprint:
        links.append('<a href="%s">Blueprint (with dependencies)</a>' % e(blueprint))
    links.append('<a href="https://github.com/%s/tree/main/papers/%s">Sources</a>' % (e(REPO), e(p.dir)))
    if pr:
        links.append('<a href="https://github.com/%s/pull/%d">Pull request and reports</a>' % (e(REPO), pr))
    out.append('<p class="links">%s</p>' % " ".join(links))
    out.append("</article>")
    return "\n".join(out)


def browse_html(rmaps, ps):
    """The search box and filters, and the tree domain > roadmap > sub-roadmap with the number of papers
    under each node (owner, 2026-11-30). Filtering is done in the page (JS below), without a server."""
    e = html.escape
    count = {}
    for p in ps:
        for r in ancestors(rmaps, p.roadmap):
            count[r] = count.get(r, 0) + 1
    children = {}
    for r, (dom, par) in rmaps.items():
        children.setdefault(par, []).append(r)

    def node(r):
        kids = sorted(children.get(r, []))
        s = '<li><a data-roadmap="%s">%s</a> (%d)' % (e(r), e(r), count.get(r, 0))
        if kids:
            s += "<ul>%s</ul>" % "".join(node(k) for k in kids)
        return s + "</li>"

    domains = sorted({d for d, _ in rmaps.values()})
    parts = ['<nav class="tree"><b>Browse by domain and roadmap</b> (a sub-roadmap is listed under its parent)<ul>']
    for d in domains:
        roots = sorted(r for r, (dd, par) in rmaps.items() if dd == d and (par is None or par not in rmaps))
        parts.append('<li><a data-domain="%s">%s</a><ul>%s</ul></li>' % (e(d), e(d), "".join(node(r) for r in roots)))
    parts.append('<li><a data-roadmap="">All papers</a></li></ul></nav>')

    def opts(r, depth):
        s = '<option value="%s">%s%s</option>' % (e(r), "&nbsp;&nbsp;" * depth + ("› " if depth else ""), e(r))
        return s + "".join(opts(k, depth + 1) for k in sorted(children.get(r, [])))
    roadmap_opts = "".join(opts(r, 0) for r in sorted(r for r, (d, par) in rmaps.items()
                                                       if par is None or par not in rmaps))
    filters = """<div class="filters">
<input type="search" id="q" placeholder="Search titles, abstracts, keywords, roadmaps (e.g. minimax, batched, log log)" aria-label="Search">
<select id="roadmap" aria-label="Roadmap"><option value="">All roadmaps</option>%s</select>
<select id="minscore" aria-label="Interest"><option value="">Any interest</option><option value="4">Interest ≥ 4</option>
<option value="6">Interest ≥ 6</option><option value="8">Interest ≥ 8</option></select>
<select id="stage" aria-label="Verification"><option value="">Any verification</option>
<option value="verified">Lean-verified</option><option value="formalising">Being formalised</option>
<option value="refereed">Refereed only</option></select>
<select id="sort" aria-label="Sort"><option value="new">Newest first</option><option value="old">Oldest first</option>
<option value="score">Highest interest first</option></select>
</div>""" % roadmap_opts
    return filters, "".join(parts)


JS = r"""
(function(){
  var q=document.getElementById('q'),rm=document.getElementById('roadmap'),ms=document.getElementById('minscore'),
      st=document.getElementById('stage'),so=document.getElementById('sort'),cnt=document.getElementById('count'),dom='';
  var cards=[].slice.call(document.querySelectorAll('article.card'));
  function apply(){
    var words=q.value.toLowerCase().split(/\s+/).filter(Boolean),r=rm.value,m=parseFloat(ms.value||'-1'),s=st.value,n=0;
    cards.forEach(function(c){
      var ok=words.every(function(w){return c.dataset.text.indexOf(w)>=0;});
      if(ok&&r) ok=(' '+c.dataset.roadmaps+' ').indexOf(' '+r+' ')>=0;
      if(ok&&dom) ok=c.dataset.domain===dom;
      if(ok&&m>=0) ok=c.dataset.score!==''&&parseFloat(c.dataset.score)>=m;
      if(ok&&s) ok=c.dataset.stage===s;
      c.style.display=ok?'':'none'; if(ok) n++;
    });
    var sec=document.getElementById('results'),cs=[].slice.call(sec.querySelectorAll('article.card'));
    cs.sort(function(a,b){
      if(so.value==='score'){var x=parseFloat(a.dataset.score||'-1'),y=parseFloat(b.dataset.score||'-1');if(x!==y)return y-x;}
      return so.value==='new'?b.dataset.num.localeCompare(a.dataset.num):a.dataset.num.localeCompare(b.dataset.num);});
    cs.forEach(function(c){sec.appendChild(c);});
    cnt.textContent=n+' paper'+(n===1?'':'s')+' shown';
    try{localStorage.setItem('inc-filters-v2',JSON.stringify({q:q.value,r:r,m:ms.value,s:s,o:so.value,d:dom}));}catch(e){}
  }
  try{var f=JSON.parse(localStorage.getItem('inc-filters-v2')||'{}');q.value=f.q||'';rm.value=f.r||'';ms.value=f.m||'';
      st.value=f.s||'';so.value=f.o||'new';dom=f.d||'';}catch(e){}
  [q,rm,ms,st,so].forEach(function(x){x.addEventListener('input',apply);x.addEventListener('change',apply);});
  document.querySelectorAll('.tree a').forEach(function(a){a.addEventListener('click',function(){
    if(a.dataset.domain!==undefined){dom=a.dataset.domain;rm.value='';}else{dom='';rm.value=a.dataset.roadmap;}
    apply();});});
  apply();
})();
"""


def write_stats(repo, out, head, today, audit=None):
    """stats.html and stats.json (scripts/stats.py); a failure gives a page that says so. audit: the
    statuses the main page uses (--audit), so that both pages say the same."""
    try:
        data = S.collect(repo, audit=audit)
        body = S.html_fragment(data)
        with open(os.path.join(out, "stats.json"), "w", encoding="utf-8") as f:
            json.dump(data, f, indent=1, ensure_ascii=False)
        for w in data["warnings"]:
            print("warning: stats: %s" % w, file=sys.stderr)
    except Exception as e:  # never stops the main page
        print("warning: stats: %s: %s" % (type(e).__name__, e), file=sys.stderr)
        body = '<p class="warn">The statistics could not be computed in this build.</p>'
    page = shell("stats.html", "Incognita: statistics",
                 "Statistics of the Incognita agents: production, quality, formalisation and cost.", """<h1>Incognita: statistics</h1>
<p class="sub">Live overview of what the agents wrote, what the referees and Lean verified, and what the sessions cost.
Computed from GitHub and <code>main</code> only by <code>scripts/stats.py</code>. Machine-readable: <a href="stats.json">stats.json</a>.</p>
<p class="meta">On this page: <a href="#formalisation">Papers &amp; Lean</a> · <a href="#quality">Verification</a> ·
<a href="#cost">Cost &amp; models</a> · <a href="#reuse">Reuse &amp; library</a> · <a href="#size">Size</a> · <a href="#details">Detailed tables</a></p>
%s
<footer>Generated by <code>scripts/stats.py</code> from <code>main</code> at <code>%s</code>, %s. Rebuilt every day.</footer>""" % (
        body, html.escape(head), today))
    with open(os.path.join(out, "stats.html"), "w", encoding="utf-8") as f:
        f.write(page)


def write_how(repo, out, head, today):
    """how-it-works.html, from the owner's file docs/site/how-it-works.html (text and figures); the footer
    gives the date of the last change of AGENTS.md, which is authoritative, beside the date the text
    states, so that a reader sees when the page may be behind the rules. Returns whether it was written."""
    try:
        with open(os.path.join(repo, "docs", "site", "how-it-works.html"), encoding="utf-8") as f:
            content = f.read()
    except OSError as e:  # never stops the main page
        print("warning: how it works: %s" % e, file=sys.stderr)
        return False
    rules = git(repo, "log", "-1", "--format=%cs", "--", "AGENTS.md").strip() or "?"
    page = shell("how-it-works.html", "Incognita: how it works",
                 "How Incognita works: papers written and refereed by AI agents, formalised in Lean 4 and certified; "
                 "the layers of verification, the certification levels and their limits.",
                 """<h1>Incognita: how it works</h1>
%s
<footer>The rules themselves are in <a href="https://github.com/%s/blob/main/AGENTS.md">AGENTS.md</a>, last changed on %s.
Page built by <code>scripts/site.py</code> from <code>main</code> at <code>%s</code>, %s.</footer>""" % (
                     content, html.escape(REPO), html.escape(rules), html.escape(head), today))
    with open(os.path.join(out, "how-it-works.html"), "w", encoding="utf-8") as f:
        f.write(page)
    return True


def main(argv):
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", default=".")
    ap.add_argument("--out", required=True)
    ap.add_argument("--pdfs", default=None)
    ap.add_argument("--audit", default=None,
                    help="statuses of `lake exe audit --status` (the artifact of a green CI run on this commit)")
    a = ap.parse_args(argv)
    os.makedirs(a.out, exist_ok=True)
    tree = C.Tree(a.repo)
    ps, certs = C.certify(tree, a.audit)
    cards = []
    files = []   # the PDFs of the page, for the sitemap
    # All the papers, newest first, the setting papers (kind "definitions", item F0) among them with a
    # badge (owner, 2026-11-30; they were hidden from 2026-11-17 to 2026-11-30).
    rmaps = roadmap_tree(tree)
    shown = ps
    for p in sorted(shown, key=lambda q: q.num, reverse=True):
        c = certs[p.prefix]
        pdf = blueprint = None
        if a.pdfs:
            src = os.path.join(a.pdfs, p.dir + ".pdf")
            if os.path.exists(src):
                shutil.copy(src, os.path.join(a.out, p.prefix + ".pdf"))
                pdf = p.prefix + ".pdf"
            src = os.path.join(a.pdfs, p.dir + "-blueprint.pdf")
            if os.path.exists(src):
                shutil.copy(src, os.path.join(a.out, p.prefix + "-blueprint.pdf"))
                blueprint = p.prefix + "-blueprint.pdf"
        files += [f for f in (pdf, blueprint) if f]
        pr = added_by_pr(a.repo, p.dir)
        score, reason, url = interest(pr)
        cards.append(card(p, c, pdf, score, reason, url, pr, blueprint, rmaps))
    head = git(a.repo, "rev-parse", "--short=12", "HEAD").strip() or "?"
    filters, tree_html = browse_html(rmaps, shown)
    today = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d %H:%M UTC")
    katex = """<link rel="stylesheet" href="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/katex.min.css">
<script defer src="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/katex.min.js"></script>
<script defer src="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/contrib/auto-render.min.js"
 onload="renderMathInElement(document.body,{delimiters:[{left:'$',right:'$',display:false}],throwOnError:false})"></script>
"""
    page = shell("index.html", TITLE, DESCRIPTION, """<h1>Incognita: accepted papers</h1>
<p class="sub">Research by AI agents, refereed by AI agents, then verified in Lean 4. Each paper shows its three stages
of verification: <b>refereeing</b> (two AI referees accepted it), <b>Lean</b> (every result of the paper frozen and proved; until then, how many are),
<b>gardening</b> (re-checked later: the Lean statements against the paper, no claim missing, the numbers). A paper that is only refereed has not been checked by Lean: read it
as a preprint. The PDF prints the same certification under its title and a green box under each Lean-verified
statement; the blueprint is the same text with the dependencies of every statement and proof printed, for
formalisers. Each roadmap also has a <b>setting paper</b>, which only fixes its definitions (marked "setting paper").
The levels and the interest scale are defined on <a href="how-it-works.html">How it works</a>.
Papers are listed from the newest. Sources: the <a href="https://github.com/%s">repository</a>.</p>
%s
%s
<p class="count" id="count"></p>
<section id="results">
%s
</section>
<footer>Generated by <code>scripts/site.py</code> from <code>main</code> at <code>%s</code>, %s. Rebuilt at every change of
the papers or of their verification, and every day.</footer>""" % (
        html.escape(REPO), tree_html, filters,
        "\n".join(cards) or "<p>No accepted paper yet.</p>", html.escape(head), today), head=katex, script=JS)
    with open(os.path.join(a.out, "index.html"), "w", encoding="utf-8") as f:
        f.write(page)
    write_stats(a.repo, a.out, head, today, a.audit)
    files.append("stats.html")
    if write_how(a.repo, a.out, head, today):
        files.append("how-it-works.html")
    open(os.path.join(a.out, ".nojekyll"), "w").close()
    with open(os.path.join(a.out, GOOGLE_VERIFICATION), "w", encoding="utf-8") as f:
        f.write("google-site-verification: %s" % GOOGLE_VERIFICATION)
    # sitemap.xml: the page and its PDFs (for search engines; submit it in Google Search Console).
    day = today[:10]
    urls = [BASE] + [BASE + f for f in files]
    with open(os.path.join(a.out, "sitemap.xml"), "w", encoding="utf-8") as f:
        f.write('<?xml version="1.0" encoding="UTF-8"?>\n<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n')
        for u in urls:
            f.write("  <url><loc>%s</loc><lastmod>%s</lastmod></url>\n" % (html.escape(u), day))
        f.write("</urlset>\n")
    print("%s: %d papers (%d setting papers)"
          % (os.path.join(a.out, "index.html"), len(shown), sum(1 for p in shown if p.kind == "definitions")))


if __name__ == "__main__":
    main(sys.argv[1:])
