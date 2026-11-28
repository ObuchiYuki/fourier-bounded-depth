#!/usr/bin/env python3
"""Standalone verifier for "Bounded-depth linear circuits for finite Fourier transforms".

Uses only the Python standard library (Python 3.10+).

  python3 verify.py          # a few seconds
  python3 verify.py --deep   # more and larger random circuits

The spectral input (OpenAI's rectangle price of the character table) cannot be checked
numerically; it is used, and checked, only in the Lean formalization. This script checks
everything else independently of the Lean code:

  1. Exponent algebra: for s, c > 0 with c^2 + s^2 = 1 and theta = s/(c+s),
     (1+s)/(c+s) = theta + sqrt(1 - 2 theta + 2 theta^2); the table of e(1/d) - 1;
     e(1/d) - 1 = 1/(2d(d-1)) - O(1/d^4).
  2. Lemma G (combinatorial, field-independent): for random layered linear circuits over
     GF(p) of depths 2..6 with mixed degree distributions,
       (a) the matrices M_g of the degree-class groups sum to the computed matrix,
       (b) every group with a dead layer (a node class with a zero degree) gives M_g = 0,
       (c) supp(M_g) * rank(M_g)^(d-1) <= 2^d * prod_s S_s for every group,
       (d) the number of nonzero groups is at most B^(2(d-1)), B = floor(log2 S) + 1.
  3. Kronecker (Yates) circuits for the Walsh-Hadamard matrix over GF(p): the same checks,
     and the ratio in (c) is exactly 2^-d (the bound of Lemma G is tight up to 2^d).
  4. Character tables: for G = Z/q^r (and products) over GF(p) with p = 1 mod exp(G), the
     table is invertible (the admissibility condition); no proved bound is violated by the
     standard depth-d Kronecker circuits (wires d * N^(1+1/d) >= d * N^(e(1/d))).
"""
import itertools
import math
import random
import sys

P = 1_000_003  # prime
OK = True


def check(cond, msg):
    global OK
    if cond:
        print("  PASS", msg)
    else:
        OK = False
        print("  FAIL", msg)


# ------------------------------------------------------------------ linear algebra mod P

def matmul(A, B):
    n, m, k = len(A), len(B), len(B[0]) if B else 0
    C = [[0] * k for _ in range(n)]
    for i in range(n):
        Ai = A[i]
        Ci = C[i]
        for t in range(m):
            a = Ai[t]
            if a:
                Bt = B[t]
                for j in range(k):
                    if Bt[j]:
                        Ci[j] = (Ci[j] + a * Bt[j]) % P
    return C


def rank(A):
    M = [row[:] for row in A]
    r = 0
    rows, cols = len(M), len(M[0]) if M else 0
    for c in range(cols):
        piv = next((i for i in range(r, rows) if M[i][c]), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = pow(M[r][c], P - 2, P)
        M[r] = [x * inv % P for x in M[r]]
        for i in range(rows):
            if i != r and M[i][c]:
                f = M[i][c]
                M[i] = [(x - f * y) % P for x, y in zip(M[i], M[r])]
        r += 1
    return r


def supp(A):
    return sum(1 for row in A for x in row if x)


def diag_select(n, sel):
    return [[1 if (i == j and sel[i]) else 0 for j in range(n)] for i in range(n)]


# ------------------------------------------------------------------ 1. exponents

def e(theta):
    return theta + math.sqrt(1 - 2 * theta + 2 * theta * theta)


def check_exponents():
    print("1. exponent algebra")
    worst = 0.0
    for i in range(1, 200):
        theta = i / 200
        # s/(c+s) = theta with c^2 + s^2 = 1
        s = theta / math.hypot(theta, 1 - theta)
        c = (1 - theta) / math.hypot(theta, 1 - theta)
        worst = max(worst, abs((1 + s) / (c + s) - e(theta)), abs(c * c + s * s - 1))
    check(worst < 1e-12, f"(1+s)/(c+s) = e(theta) on a grid (max error {worst:.1e})")
    table = {2: 0.2071, 3: 0.0787, 4: 0.0406, 5: 0.0246, 6: 0.0165, 8: 0.0089}
    got = {d: round(e(1 / d) - 1, 4) for d in table}
    check(got == table, f"e(1/d) - 1 = {got}")
    check(abs(e(0.5) - (1 + math.sqrt(2)) / 2) < 1e-15, "e(1/2) = (1 + sqrt 2)/2")
    check(all(abs((1 + math.sqrt(1 + (d - 1) ** 2)) / d - e(1 / d)) < 1e-12 for d in range(2, 50)),
          "e(1/d) = (1 + sqrt(1 + (d-1)^2))/d")
    errs = [abs(e(1 / d) - 1 - 1 / (2 * d * (d - 1))) * d ** 4 for d in range(3, 400)]
    check(max(errs) < 1.0, f"|e(1/d) - 1 - 1/(2d(d-1))| <= 1/d^4 for 3 <= d < 400 (max d^4*err {max(errs):.3f})")


# ------------------------------------------------------------------ 2. Lemma G

def classes(layers):
    """layers[0..d-1]: L_1 (m x n_in), ..., L_d (n_out x m). Node layers t = 0..d-2
    sit between layers[t] (incoming) and layers[t+1] (outgoing)."""
    d = len(layers)
    S = sum(supp(L) for L in layers)
    B = S.bit_length()  # floor(log2 S) + 1
    cls = []
    for t in range(d - 1):
        Lin, Lout = layers[t], layers[t + 1]
        m = len(Lin)
        row = []
        for j in range(m):
            indeg = sum(1 for x in Lin[j] if x)
            outdeg = sum(1 for r in Lout if r[j])
            if indeg == 0 or outdeg == 0:
                row.append(None)
            else:
                a, b = indeg.bit_length() - 1, outdeg.bit_length() - 1
                assert a < B and b < B
                row.append((a, b))
        cls.append(row)
    return cls, S, B


def check_lemma_g(layers, label, expect_ratio=None):
    d = len(layers)
    cls, S, B = classes(layers)
    total = layers[0]
    for L in layers[1:]:
        total = matmul(L, total)
    prodS = math.prod(supp(L) for L in layers)
    present = [sorted(set(row), key=lambda x: (x is None, x)) for row in cls]
    acc = [[0] * len(total[0]) for _ in total]
    ok_sum = ok_dead = ok_g = True
    nonzero = 0
    ratios = []
    for g in itertools.product(*present):
        M = layers[0]
        for t in range(d - 1):
            M = matmul(diag_select(len(M), [c == g[t] for c in cls[t]]), M)
            M = matmul(layers[t + 1], M)
        acc = [[(x + y) % P for x, y in zip(r1, r2)] for r1, r2 in zip(acc, M)]
        sp = supp(M)
        if any(x is None for x in g):
            ok_dead &= sp == 0
            continue
        if sp:
            nonzero += 1
            rk = rank(M)
            lhs, rhs = sp * rk ** (d - 1), 2 ** d * prodS
            ok_g &= lhs <= rhs
            ratios.append(lhs / rhs)
    ok_sum = acc == total
    ok_cnt = nonzero <= B ** (2 * (d - 1))
    good = ok_sum and ok_dead and ok_g and ok_cnt
    if expect_ratio is not None:
        good &= bool(ratios) and abs(max(ratios) - expect_ratio) < 1e-12
    return good, nonzero, max(ratios) if ratios else 0.0


def random_layer(rows, cols, rng, mode):
    A = [[0] * cols for _ in range(rows)]
    for i in range(rows):
        if mode == "power":
            deg = min(cols, max(0, int(rng.paretovariate(1.2)) - 1))
        elif mode == "dense":
            deg = rng.randint(0, cols)
        else:
            deg = rng.randint(0, min(3, cols))
        for j in rng.sample(range(cols), deg):
            A[i][j] = rng.randrange(1, P)
    return A


def check_random(deep):
    print("2. Lemma G on random layered circuits over GF(p)")
    rng = random.Random(20261128)
    count = 0
    allgood = True
    worst = 0.0
    trials = 120 if deep else 40
    for _ in range(trials):
        d = rng.randint(2, 6 if deep else 5)
        mode = rng.choice(["power", "dense", "sparse"])
        n_in, n_out = rng.randint(2, 9), rng.randint(2, 9)
        widths = [n_in] + [rng.randint(2, 9) for _ in range(d - 1)] + [n_out]
        layers = [random_layer(widths[t + 1], widths[t], rng, mode) for t in range(d)]
        good, _, r = check_lemma_g(layers, "random")
        allgood &= good
        worst = max(worst, r)
        count += 1
    check(allgood, f"{count} random circuits: sum identity, dead groups vanish, "
                   f"supp*rank^(d-1) <= 2^d prod S, #groups <= B^(2(d-1)) (max ratio {worst:.3f})")


# ------------------------------------------------------------------ 3. Kronecker circuits

def kron(A, B):
    return [[a * b % P for a in ra for b in rb] for ra in A for rb in B]


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def check_kronecker():
    print("3. Kronecker (Yates) circuits for Walsh-Hadamard")
    H = [[1, 1], [1, P - 1]]
    allgood = True
    for d, a in [(2, 1), (2, 2), (3, 1), (3, 2), (4, 1)]:
        Ha = H
        for _ in range(a - 1):
            Ha = kron(Ha, H)
        q = len(Ha)
        layers = []
        for t in range(d):
            L = eye(1)
            for u in range(d):
                L = kron(L, Ha if u == t else eye(q))
            layers.append(L)
        good, nz, r = check_lemma_g(layers, f"H^{d*a}", expect_ratio=2 ** -d)
        allgood &= good
        N = q ** d
        wires = sum(supp(L) for L in layers)
        allgood &= wires == d * N * q
    check(allgood, "depths 2-4: Lemma G holds and is tight up to the factor 2^d (ratio = 2^-d)")


# ------------------------------------------------------------------ 4. character tables

def char_table(qs, p):
    """Character table of Z/q1 x ... x Z/qr over GF(p), p = 1 mod lcm(qs)."""
    ex = math.lcm(*qs)
    assert (p - 1) % ex == 0
    primes = [f for f in range(2, p) if (p - 1) % f == 0 and all(f % h for h in range(2, f))]
    g = next(x for x in range(2, p) if all(pow(x, (p - 1) // f, p) != 1 for f in primes))
    zeta = pow(g, (p - 1) // ex, p)
    elems = list(itertools.product(*[range(q) for q in qs]))
    return [[pow(zeta, sum(ex // q * x * y for q, x, y in zip(qs, chi, el)) % ex, p)
             for el in elems] for chi in elems]


def check_characters():
    print("4. character tables and consistency with known upper bounds")
    ok = True
    for qs, p in [((3,), 7), ((3, 3), 7), ((2, 2, 2), 3), ((4, 2), 5), ((5,), 11), ((3, 3, 3), 13)]:
        T = char_table(qs, p)
        global P
        old, P = P, p
        ok &= rank(T) == len(T)
        P = old
    check(ok, "character tables of several groups have full rank over admissible GF(p)")
    ok = True
    for d in range(2, 9):
        for logN in range(d, 200, d):
            N = 2.0 ** logN
            ok &= d * N ** (1 + 1 / d) >= d * N ** e(1 / d)
    check(ok, "Kronecker circuits (d * N^(1+1/d) wires) respect the lower bound d * N^(e(1/d))")


def main():
    deep = "--deep" in sys.argv
    check_exponents()
    check_random(deep)
    check_kronecker()
    check_characters()
    print("ALL PASS" if OK else "SOME CHECKS FAILED")
    sys.exit(0 if OK else 1)


if __name__ == "__main__":
    main()
