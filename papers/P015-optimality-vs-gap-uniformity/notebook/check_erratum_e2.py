"""P015, erratum E2: checks the sentences of "Interpretation of Figure 1" on the saved results (results.json).

    python3 notebook/check_erratum_e2.py > notebook/check_erratum_e2.txt        (no simulation, instantaneous)

Regret = gap x count of the bad arm; the half-width of the 95% band is in parentheses.
"""
import json
import pathlib

R = json.loads((pathlib.Path(__file__).parent / "results.json").read_text())
GRID, GAPS = R["grid"], R["gaps"]
NAMES = ["NAP16", "NAP28", "UCB", "TS", "BaSE"]


def reg(name, gap, l):
    d = R["curves"][f"{name}/{gap}"]
    return gap * d["mean"][l], gap * d["half"][l]


def compare(name, other, gap, l):
    """'above', 'below' or 'equal' for the means, with '~' when the two bands overlap."""
    (m, h), (n, k) = reg(name, gap, l), reg(other, gap, l)
    word = "equal" if m == n else "above" if m > n else "below"
    return word + ("~" if m != n and abs(m - n) <= h + k else "")


print("Regret at the batch ends")
for gap in GAPS:
    print(f"gap {gap}")
    for l, t in enumerate(GRID):
        print(f"  {t:7d}  " + "  ".join("%s %.3f (%.3f)" % (n, *reg(n, gap, l)) for n in NAMES))

print("\nNAP against UCB and Thompson sampling ('~': the bands overlap)")
for gap in GAPS:
    for l, t in enumerate(GRID):
        print(f"  gap {gap:<5} end {t:7d}  " + "  ".join(
            f"{n} vs {o}: {compare(n, o, gap, l):7s}" for n in ("NAP16", "NAP28") for o in ("UCB", "TS")))

small, last = GAPS[:3], len(GRID) - 1
print("\nLargest ratio NAP / (UCB or TS) at the gaps", small)
for label, ends in (("up to the end %d" % GRID[last - 1], range(last)), ("at the end %d" % GRID[last], [last])):
    print("  %s: %.3f" % (label, max(reg(n, g, l)[0] / reg(o, g, l)[0]
                                     for n in ("NAP16", "NAP28") for o in ("UCB", "TS") for g in small for l in ends)))
print("Share of the rounds given to the bad arm at the end %d:" % GRID[last - 1],
      ", ".join("gap %s %s %.3f" % (g, n, R["curves"][f"{n}/{g}"]["mean"][last - 1] / GRID[last - 1])
                for g in small for n in ("NAP16", "NAP28", "UCB", "TS")))
