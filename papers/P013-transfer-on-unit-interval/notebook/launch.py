"""Runs the four simulation jobs of P013 in parallel (a few minutes on 4 cores).

Usage, from this directory: python3 launch.py C (C = 25 for out_*.txt, C = 5 for out5_*.txt);
then python3 fig13.py.
"""
import subprocess
import sys

C = sys.argv[1] if len(sys.argv) > 1 else "25"
PRE = "out_" if C == "25" else "out%s_" % C
JOBS = [("rtv", "100", "12", PRE + "rtv_a.txt"), ("rtv", "112", "12", PRE + "rtv_b.txt"),
        ("klucb", "100", "24", PRE + "klucb.txt"), ("kltr", "100", "24", PRE + "kltr.txt")]
procs = []
for algo, seed, runs, out in JOBS:
    f = open(out, "w")
    procs.append(subprocess.Popen(["python3", "sim13.py", algo, C, "3000", runs, seed],
                                  stdout=f, stderr=subprocess.STDOUT, start_new_session=True))
print("started", [p.pid for p in procs])
