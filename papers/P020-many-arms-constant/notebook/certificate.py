"""Certificates of P020 (Lemma lem:cert, upper bound; Lemma lem:certlow, lower bound).

Exact arithmetic: every number is a decimal.Decimal; the module documents its operations and its
exp as correctly rounded, so each operation below is an upper bound (ROUND_CEILING) or a lower bound
(ROUND_FLOOR) as written. Usage:
    python3 certificate.py lower        # about a second
    python3 certificate.py upper a b    # blocks a..b-1 of the NB blocks of cells
    python3 certificate.py upper        # all the blocks, on 4 processes (about a minute)
"""
import sys
from decimal import Decimal as D, Context, ROUND_CEILING, ROUND_FLOOR
from fractions import Fraction as Q

UP, LO = Context(prec=28, rounding=ROUND_CEILING), Context(prec=28, rounding=ROUND_FLOOR)
TINY = D("1e-24")          # margin for exp, which rounds half-even whatever the context


def up(q):
    return UP.divide(D(q.numerator), D(q.denominator))


def lo(q):
    return LO.divide(D(q.numerator), D(q.denominator))


def exp_up(x):
    return UP.multiply(UP.exp(x), D(1) + TINY)


def exp_lo(x):
    return LO.multiply(LO.exp(x), D(1) - TINY)


# ------------------------------------------------------------------ the schedule (Definition def:schedule)
J, H, EPS = 400, Q(10**6), Q(1, 10**6)
al = [max(Q(84, 100), Q(56, 100) * Q(J, j)) for j in range(1, J + 1)]
cl = [Q(69, 100) * Q(j, J) ** 3 for j in range(1, J + 1)]
b = [min(H, max(Q(0), Q(65, 100) * Q(J, j) ** 3 - Q(27, 100))) for j in range(1, J + 1)]
b[-1] = Q(0)
u = [cl[0]] + [cl[i] - cl[i - 1] for i in range(1, J)]
A = al[-1]
assert A == Q(84, 100) and all(b[i] >= b[i + 1] for i in range(J - 1)) and min(al) == A


def ext(i, B):
    """The function x_i(B) of Definition def:Phi."""
    return (al[i] - A) * B / A if B < A else max(al[i] - B, Q(0))


def xsum(B):
    """[X_1(B), ..., X_J(B)], rounded up."""
    s, out = D(0), []
    for i in range(J):
        s = UP.add(s, up(u[i] * ext(i, B)))
        out.append(s)
    return out


XB = []                    # r-part at B = b_s: X_s(b_s) - (1 - c_s) b_s
for s in range(J):
    XB.append(up(sum((u[i] * ext(i, b[s]) for i in range(s + 1)), Q(0)) - (1 - cl[s]) * b[s]))
CU = [up(c) for c in cl]


def cell(Ml, Mr):
    """Upper bound of Phi(M) for all M in [Ml, Mr]."""
    low, high = max(Ml - EPS, Q(0)), Mr + EPS
    e = next(i for i in range(J) if b[i] <= low) if Ml > EPS else J - 1
    top = xsum(min(max(A, Ml), Mr))           # B -> x_i(B) increases on [0,A], decreases after
    pay = [UP.add(UP.multiply(up(Mr), CU[i]), top[i]) for i in range(J)]
    Bt = min(A, high)
    xt = xsum(Bt)
    first, MR, BT = True, up(Mr), Bt
    F, lam, Sprev, best = D(0), D(0), D(1), D(0)
    for s in range(J):
        rate = 2 * al[s] * max(Ml - al[s], Q(0)) * u[s]
        lam = LO.add(lam, lo(rate))
        S = exp_up(-lam)
        p = pay[max(s, e)]
        # Abel summation: F = sum_i (S_{i-1} - S_i) pay_i is increasing in every S_i, i < s, and the
        # term S_s (fin - pay_s) is added with fin >= pay_s, so upper bounds of the S_i may be used.
        F_new = UP.add(F, UP.multiply(UP.subtract(Sprev, S) if Sprev > S else D(0), p))
        if b[s] <= high:
            fin = max(p, UP.add(MR, XB[s]))
            if Bt >= b[s]:
                fin = max(fin, UP.add(MR, UP.subtract(xt[s], lo((1 - cl[s]) * Bt))))
            best = max(best, UP.add(F_new, UP.multiply(S, fin)))
        F, Sprev = F_new, S
    return best


def edges():
    """Cells: [0, 0.02], then geometric: ratio 1+1/600 up to 12, 1+1/60 up to H + 1."""
    E = [Q(0), Q(2, 100)]
    while E[-1] < 12:
        E.append(Q(int(E[-1] * (1 + Q(1, 600)) * 10**9), 10**9))
    while E[-1] < H + 1:
        E.append(min(H + 1, Q(int(E[-1] * (1 + Q(1, 60)) * 10**6), 10**6)))
    return E


NB = 64


def block(k):
    E = edges()
    best = (D(0), None)
    for i in range(k, len(E) - 1, NB):
        v = cell(E[i], E[i + 1])
        if v > best[0]:
            best = (v, float(E[i]))
    return best


# ------------------------------------------------------------------ lower bound (Lemma lem:certlow)
def lower():
    a, a1, d, p = Q(8, 5), Q(39, 10), 6, Q(27, 1000)
    lam = a * a / 2
    c, C = (d - 1) * lam + a1 * a1 / 2, d * lam + a1 * a1 / 2
    k = p * d * (a1 - a)
    # psi(y) = (1-p) a y + k (1-y) e^{-c y} is convex on [0,1];
    # the bound is E[inf_{y' >= Y} psi(y')] + p a1 (1-e^{-C})/C, with Y = min(Exp(lam), 1).
    # Grid i/N. Let m be the minimum of psi on the grid, at index q. psi is convex, hence increasing on
    # [(q+1)/N, 1], and its minimum on [0,1] is >= m - slack, where slack >= max|psi'| / N.
    N = 20000

    def psi_lo(y):
        return LO.add(lo((1 - p) * a * y), LO.multiply(lo(k * (1 - y)), exp_lo(-up(c * y))))

    vals = [psi_lo(Q(i, N)) for i in range(N + 1)]
    q = min(range(N + 1), key=vals.__getitem__)
    floor = LO.subtract(vals[q], up(((1 - p) * a + k * (1 + c)) / N))
    tot = D(0)
    for i in range(N):                                 # Y in (i/N, (i+1)/N]
        w = LO.subtract(exp_lo(-up(lam * Q(i, N))), exp_up(-lo(lam * Q(i + 1, N))))
        tot = LO.add(tot, LO.multiply(w, floor if i <= q + 1 else vals[i]))
    tot = LO.add(tot, LO.multiply(exp_lo(-up(lam)), vals[N]))
    extra = LO.multiply(lo(p * a1 / C), LO.subtract(D(1), exp_up(-lo(C))))
    return LO.add(tot, extra)


if __name__ == "__main__":
    if sys.argv[1] == "lower":
        print("lower bound >=", lower())
    elif len(sys.argv) == 4:
        r = [block(k) for k in range(int(sys.argv[2]), int(sys.argv[3]))]
        print(max(r))
    else:
        from multiprocessing import Pool
        with Pool(4) as pool:
            r = pool.map(block, range(NB))
        print("cells:", len(edges()) - 1, " max of the cell bounds <=", max(r))
