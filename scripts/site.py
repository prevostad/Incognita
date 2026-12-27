#!/usr/bin/env python3
"""The public site (GitHub Pages), in two pages (owner, 2026-12-27): the home page, which presents the
system and lists the accepted papers, and How it works.

Usage: python3 scripts/site.py --out <dir> [--pdfs <dir>] [--audit <file>]
  --pdfs: the compiled PDFs, named <paper directory>.pdf (the reader build, copied to <out>/<prefix>.pdf,
          which the title of the paper opens) and <paper directory>-blueprint.pdf (the blueprint build,
          copied to <out>/<prefix>-blueprint.pdf).

The text of the pages is the owner's, in docs/site/: home.html, how-it-works.html, and what both show,
cycle.svg and contact.html. This script adds the head, the navigation and the footer, and replaces each
{{name}} of the text (fill) by a file of docs/site/, the table of the papers, or a number. A missing file
or an unknown name stops the build: the workflow then deploys nothing, and the previous site stays.

The verification comes from scripts/certify.py (the audit's statuses with --audit, as the workflow
Site passes them, else the proof markers of catalogue/results/; the merge trailers and
catalogue/garden.md), as in the PDFs, which print the same certification line. The interest score is read
from the last scope report on the pull request that added the paper (trusted: written by INCOGNITA_OWNER
with the loop's marker), through the GitHub API (GH_TOKEN or GITHUB_TOKEN); without network it is shown
as unknown. The size of the project and the numbers come from scripts/stats.py, all of whose data is
published as stats.json; when they cannot be computed, the pages are built without them.
Written by Claude for the owner, 2026-11-15.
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
TOKEN = os.environ.get("GH_TOKEN") or os.environ.get("GITHUB_TOKEN") or ""
# The public address of the page (GitHub Pages of the repository), for the sitemap and the canonical link.
BASE = "https://%s.github.io/%s/" % (REPO.split("/")[0], REPO.split("/")[1])
# Google Search Console ownership file of BASE: keep it, or the property loses its verified status.
GOOGLE_VERIFICATION = "google52ce3608d385a771.html"
TITLE = "Incognita: autonomous research in mathematics, verified in Lean"
DESCRIPTION = ("A system in which AI agents do research in mathematics: they write papers, referee them and prove "
               "their results in Lean 4. The accepted papers, so far on multi-armed bandits, and their PDFs.")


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
    """(score out of 10, report URL) from the last trusted scope report, or Nones."""
    if not pr:
        return None, None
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
        return None, None
    score, _reason, url = S.interest_from(S.trusted(comments))   # shared with stats.py
    return score, url


CSS = """
:root{--bg:#fbfaf7;--fg:#1d1d1f;--muted:#5f6368;--card:#fff;--line:#e3e1db;--ok:#1a7f37;--part:#9a6700;
--bad:#cf222e;--link:#0b57d0;--accent:#205ca4;--human:#b0481e;--soft:#f3f1eb;--s1:#257de0;--s2:#f47230;--s3:#00b894}
@media (prefers-color-scheme:dark){:root{--bg:#141414;--fg:#ececec;--muted:#a0a0a0;--card:#1e1e1e;--line:#333;
--ok:#3fb950;--part:#d29922;--bad:#f85149;--link:#8ab4f8;--accent:#6ca0dc;--human:#e0865c;--soft:#252525;
--s1:#338ced;--s2:#e76624;--s3:#00a888}}
*{box-sizing:border-box}
body{margin:0;background:var(--bg);color:var(--fg);font:16px/1.5 system-ui,-apple-system,"Segoe UI",sans-serif}
main{max-width:1180px;margin:0 auto;padding:32px 16px 64px}a{color:var(--link)}
h1{font-size:1.7rem;margin:0 0 6px}h2{font-size:1.2rem;margin:30px 0 8px;line-height:1.35}[id]{scroll-margin-top:14px}
.nav{display:flex;flex-wrap:wrap;gap:6px 18px;margin:0 0 22px;padding:10px 14px;background:var(--card);
border:1px solid var(--line);border-radius:8px;font-size:.92rem}
.meta{color:var(--muted);font-size:.92rem;margin:0 0 12px}.warn{color:var(--bad);font-weight:600}
footer{color:var(--muted);font-size:.85rem;margin-top:32px;border-top:1px solid var(--line);padding-top:12px}
/* the home page */
.lead1{font-size:1.1rem;color:var(--muted);margin:0 0 12px}.intro{margin:0 0 14px}.intro p{margin:0 0 9px}
@media (min-width:900px){.intro{display:grid;grid-template-columns:1fr 1fr;gap:0 34px}}
#papers{margin:22px 0 4px}.st1{margin:0 0 14px}
.kl{display:grid;grid-template-columns:max-content 1fr;gap:5px 16px;font-size:.87rem;color:var(--muted);margin:18px 0 0;
line-height:1.65}.kl dt{font-weight:600;color:var(--fg)}.kl dd{margin:0}
.kl table{width:auto;margin:4px 0 6px;font-size:.87rem}.kl td{border:0;padding:1px 14px 1px 0}
.kl td:first-child{white-space:nowrap;color:var(--fg);font-variant-numeric:tabular-nums}
.pill{display:inline-block;font-size:.84rem;font-weight:600;padding:1px 9px;border-radius:999px;white-space:nowrap;
border:1px solid var(--line);background:var(--soft)}
.pill-a,.pill-ok{border-color:var(--ok);color:var(--ok)}.pill-b{border-color:var(--accent);color:var(--accent)}
.pill-c{border-color:var(--human);color:var(--human)}.pill-warn{border-color:var(--part);color:var(--part)}
.pill-bad{border-color:var(--bad);color:var(--bad)}
/* tables */
table{border-collapse:collapse;font-size:.95rem;width:100%}
th,td{border-bottom:1px solid var(--line);padding:7px 10px;text-align:left;vertical-align:top}
th{color:var(--muted);font-weight:600}.scroll{overflow-x:auto;margin:0 0 12px}
.scroll td:first-child{white-space:nowrap;font-weight:600}.txt td:first-child{min-width:150px}
.papers{table-layout:fixed;font-size:.92rem}.papers th,.papers td{padding:6px 8px;vertical-align:middle}
.papers th{white-space:nowrap}.papers tbody tr:hover{background:var(--soft)}.papers .n{text-align:right}
.papers th:first-child{width:64px}.papers th.c-or{width:66px}.papers th.n{width:76px}.papers th.c-lv{width:150px}
.papers th.c-lean{width:178px}.papers td.c-lean,.papers td.c-lv{white-space:nowrap}
.so{all:unset;cursor:pointer}.so:hover{text-decoration:underline}.so:focus-visible{outline:2px solid var(--link);outline-offset:2px}
[aria-sort] .so::after{margin-left:4px}[aria-sort=ascending] .so::after{content:"▴"}[aria-sort=descending] .so::after{content:"▾"}
.tw{display:flex;gap:8px;align-items:center;white-space:nowrap}.tl{overflow:hidden;text-overflow:ellipsis;min-width:0}
a.tl{color:inherit;text-decoration:none}a.tl:hover{color:var(--link);text-decoration:underline}
.prog{display:inline-flex;width:110px;height:10px;border-radius:5px;overflow:hidden;background:var(--line);
vertical-align:middle;margin-right:6px}.prog .p-done{background:var(--ok)}.prog .p-part{background:var(--part)}
.of{font-variant-numeric:tabular-nums;color:var(--muted);font-size:.88rem}
/* figures */
.fig-card{background:var(--card);border:1px solid var(--line);border-radius:10px;padding:14px 16px;margin:0 0 14px}
.fig-card svg{display:block;width:100%;height:auto}.fig-card.wide{overflow-x:auto}.fig-card.wide svg{min-width:640px}
.fig-card .hit{fill:transparent}.fig-card .hit:hover{fill:var(--fg);fill-opacity:.08}
.fig-cap{font-size:.83rem;color:var(--muted);margin:8px 0 0}
@media (max-width:760px){.fig-card::before{content:"Scroll sideways to see the whole figure.";display:block;position:sticky;
left:0;font-size:.8rem;color:var(--muted);margin:0 0 6px}
.papers .c-or,.papers .n,.papers .prog{display:none}.papers th{white-space:normal}.papers th .so{font-size:.74rem}
.papers th:first-child{width:56px}.papers th.c-lv{width:118px}.papers th.c-lean{width:70px}
.papers th:first-child .so::after{content:""}.tw{flex-wrap:wrap;gap:3px;white-space:normal}
.pill{font-size:.76rem;padding:1px 6px}.txt td:first-child{min-width:0}
.kl{grid-template-columns:1fr;gap:2px}.kl dd{margin:0 0 8px}}
"""

# The navigation, the same on both pages.
NAV = [("index.html", "Home"), ("index.html#papers", "Papers"), ("how-it-works.html", "How it works"), ("#contact", "Contact")]


def nav(active):
    """The navigation bar; `active` is the file name of the current page."""
    return '<nav class="nav">%s</nav>' % " ".join(
        '<b>%s</b>' % html.escape(t) if f == active else '<a href="%s">%s</a>' % (f, html.escape(t))
        for f, t in NAV)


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


def fill(text, values):
    """The text with each {{name}} replaced by values[name]; an unknown name is an error (KeyError)."""
    return re.sub(r"\{\{(\w+)\}\}", lambda m: str(values[m.group(1)]), text)


def plain(title):
    """A title as plain text, for the tooltip and the sort: its few formulas without their TeX."""
    for a, b in ((r"\ge", "≥"), (r"\le", "≤"), (r"\mathcal", "")):
        title = re.sub(re.escape(a) + r"(?![A-Za-z])\s*", b, title)
    return re.sub(r"[\\${}]", "", title)


def row(p, c, pdf, blueprint, score, url):
    """A paper in the table of the home page; pdf, blueprint: the files the site has, or None. data-k: the key of
    a cell for the sort."""
    e = html.escape
    title = re.sub(r"\s+", " ", re.sub(r"\\\\(\[[^\]]*\])?", " ", p.title)).strip()
    name = c.status if c.status in ("disputed", "withdrawn") else C.LEVEL_NAMES[c.level]
    proved, need = len(C.proved_results(c)), len(c.required)

    def link(text, cls=""):
        return '<a%s href="%s">%s</a>' % (cls, e(pdf), text) if pdf else "<span%s>%s</span>" % (cls, text)
    level = S.level_pill(c.level, name)
    why = "; ".join(c.disputed_why) or (C.changed_note(c) if c.changed else "")
    if why:
        level = '<span title="%s">%s</span>' % (e(why), level)
    count = '<span class="of">%s</span>' % ("%d/%d" % (proved, need) if need else "no results")
    if blueprint and need:
        count = '<a href="%s" title="blueprint: each result with its Lean status">%s</a>' % (e(blueprint), count)
    cells = [("", int(p.num), link("<b>%s</b>" % e(p.prefix))),
             ("", plain(title).lower(), '<div class="tw">%s%s</div>' % (
                 link(e(title), ' class="tl" title="%s"' % e(plain(title))),
                 ' <span class="pill">setting</span>' if p.kind == "definitions" else "")),
             ("c-or", p.meta.get("origin") or "", S.origin_pill(p.meta.get("origin"))),
             ("n", -1 if score is None else score,
              "–" if score is None else '<a href="%s" title="the referee\'s report">%d/10</a>' % (e(url), score) if url else "%d/10" % score),
             ("c-lv", c.level, level),
             ("c-lean", round(proved / need, 4) if need else 1,
              (S.progress_bar(need, need - len(c.missing), proved) if need else "") + count)]
    return "<tr>%s</tr>" % "".join('<td class="%s" data-k="%s">%s</td>' % (k, e(str(v)), x) for k, v, x in cells)


def papers_table(rows):
    """The papers, newest first; a click on a head sorts them (JS)."""
    heads = (("Paper", ""), ("Title", ""), ("Origin", "c-or"), ("Interest", "n"), ("Level", "c-lv"), ("Lean progress", "c-lean"))
    return '<table class="papers"><thead><tr>%s</tr></thead><tbody>\n%s\n</tbody></table>' % ("".join(
        '<th class="%s" aria-sort="%s"><button class="so">%s</button></th>' % (k, "descending" if t == "Paper" else "none", t)
        for t, k in heads), "\n".join(rows))


def left_to_prove(certs):
    """What is left to prove in Lean, in results of the papers (the withdrawn ones aside), and where."""
    certs = {k: c for k, c in certs.items() if c.status != "withdrawn"}
    left = {k: len(c.required) - len(C.proved_results(c)) for k, c in sorted(certs.items())}
    if not any(left.values()):
        return "Every result is proved in Lean."
    return "<b>%d result%s left to prove</b> of %d: %s." % (
        sum(left.values()), "" if sum(left.values()) == 1 else "s", sum(len(c.required) for c in certs.values()),
        ", ".join("%d in %s" % (n, k) for k, n in left.items() if n))


JS = r"""
(function(){[].forEach.call(document.querySelectorAll('.papers .so'),function(b){b.onclick=function(){
  var th=b.parentNode,t=th.closest('table'),i=th.cellIndex,s=th.getAttribute('aria-sort'),
  d=s==='descending'||(s==='none'&&i===1)?1:-1,tb=t.tBodies[0];
  [].forEach.call(t.tHead.rows[0].cells,function(x){x.setAttribute('aria-sort','none');});
  th.setAttribute('aria-sort',d>0?'ascending':'descending');
  [].slice.call(tb.rows).sort(function(x,y){var a=x.cells[i].dataset.k,c=y.cells[i].dataset.k;
    return d*(isNaN(a)||isNaN(c)?a.localeCompare(c):a-c);}).forEach(function(r){tb.appendChild(r);});
};});})();
"""
KATEX = """<link rel="stylesheet" href="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/katex.min.css">
<script defer src="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/katex.min.js"></script>
<script defer src="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/contrib/auto-render.min.js"
 onload="renderMathInElement(document.querySelector('.papers'),{delimiters:[{left:'$',right:'$',display:false}],throwOnError:false})"></script>
"""


def statistics(repo, out, audit):
    """Writes stats.json (scripts/stats.py) and returns what How it works shows of it. audit: the statuses the
    table of the papers uses, so that both pages say the same."""
    try:
        data = S.collect(repo, audit=audit)
        shown = S.html_site(data)
        with open(os.path.join(out, "stats.json"), "w", encoding="utf-8") as f:
            json.dump(data, f, indent=1, ensure_ascii=False)
        for w in data["warnings"]:
            print("warning: stats: %s" % w, file=sys.stderr)
        return shown
    except Exception as e:  # never stops the pages
        print("warning: stats: %s: %s" % (type(e).__name__, e), file=sys.stderr)
        return {"size": "", "ratios": "", "numbers": '<p class="warn">The numbers could not be computed in this build.</p>'}


def main(argv):
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", default=".")
    ap.add_argument("--out", required=True)
    ap.add_argument("--pdfs", default=None)
    ap.add_argument("--audit", default=None,
                    help="statuses of `lake exe audit --status` (the artifact of a green CI run on this commit)")
    a = ap.parse_args(argv)
    os.makedirs(a.out, exist_ok=True)

    def text(name):
        with open(os.path.join(a.repo, "docs", "site", name), encoding="utf-8") as f:
            return re.sub(r"\A<!--.*?-->\s*", "", f.read(), flags=re.S)   # without its note to the editor

    def write(name, content):
        with open(os.path.join(a.out, name), "w", encoding="utf-8") as f:
            f.write(content)
    ps, certs = C.certify(C.Tree(a.repo), a.audit)
    rows, files = [], ["how-it-works.html"]   # files: the pages and PDFs of the sitemap
    for p in sorted(ps, key=lambda q: q.num, reverse=True):
        for suffix in ("", "-blueprint"):
            src = os.path.join(a.pdfs or "", p.dir + suffix + ".pdf")
            if a.pdfs and os.path.exists(src):
                shutil.copy(src, os.path.join(a.out, p.prefix + suffix + ".pdf"))
                files.append(p.prefix + suffix + ".pdf")
        pdf, blueprint = (f if f in files else None for f in (p.prefix + ".pdf", p.prefix + "-blueprint.pdf"))
        rows.append(row(p, certs[p.prefix], pdf, blueprint, *interest(added_by_pr(a.repo, p.dir))))
    head = git(a.repo, "rev-parse", "--short=12", "HEAD").strip() or "?"
    today = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d %H:%M UTC")
    footer = '\n<footer>Built from <code>main</code> at <code>%s</code>, %s. <a href="https://github.com/%s">Source on GitHub</a></footer>' % (
        html.escape(head), today, html.escape(REPO))
    values = {"cycle": '<div class="fig-card wide">%s</div>' % text("cycle.svg"), "contact": text("contact.html"),
              "table": papers_table(rows), "papers": len(ps), "alone": sum(p.meta.get("origin") == "A" for p in ps),
              "verified": sum(c.level >= 2 for c in certs.values()), "left": left_to_prove(certs)}
    write("index.html", shell("index.html", TITLE, DESCRIPTION, fill(text("home.html"), values) + footer, head=KATEX, script=JS))
    values.update(statistics(a.repo, a.out, a.audit))
    write("how-it-works.html", shell(
        "how-it-works.html", "Incognita: how it works",
        "How Incognita works: papers written and refereed by AI agents, formalised in Lean 4 and certified; the layers "
        "of verification, the certification levels and what you can rely on.", fill(text("how-it-works.html"), values) + footer))
    # The former page of statistics (until 2026-12-27): its address still leads somewhere.
    write("stats.html", '<!doctype html><title>Incognita</title><link rel="canonical" href="%show-it-works.html">'
          '<meta http-equiv="refresh" content="0;url=how-it-works.html#size"><a href="how-it-works.html#size">How it works</a>\n' % BASE)
    write(".nojekyll", "")
    write(GOOGLE_VERIFICATION, "google-site-verification: %s" % GOOGLE_VERIFICATION)
    # sitemap.xml: the pages and the PDFs (for search engines; submit it in Google Search Console).
    write("sitemap.xml", '<?xml version="1.0" encoding="UTF-8"?>\n<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'
          + "".join("  <url><loc>%s</loc><lastmod>%s</lastmod></url>\n" % (html.escape(BASE + f), today[:10]) for f in [""] + files)
          + "</urlset>\n")
    print("%s: %d papers (%d setting papers)"
          % (os.path.join(a.out, "index.html"), len(ps), sum(1 for p in ps if p.kind == "definitions")))


if __name__ == "__main__":
    main(sys.argv[1:])
