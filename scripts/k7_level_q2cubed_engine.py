#!/usr/bin/env python3
r"""
Pure-Stdlib, Zero-Float Exact Integer Definite-Quaternion Engine for S_2(q_2^3) (Norm 512)
over K_7 = Q(zeta_7)^+ and Simultaneous Multi-Frey Rigidity (E^{(1),*} + E^{(2),*}) on x^7 + y^7 = z^n.
Author: Brian Daley (Egra, brian@egra.ai)

Zero third-party imports (pure Python 3 standard library), zero floating-point arithmetic,
and zero `assert` statements (PYTHONOPTIMIZE=1 immune).

Computes EXACT integer 48x48 matrices T_{p7}, T_{p3}, T_{p13a,b,c}, T_{p29a}, T_{p41a},
T_{p5} (Nm=125), S_N (64*P_N), and Atkin-Lehner W_{q2} on Z[Gamma_bar \ G], and verifies:
  1. Exact integer norm-vector enumeration via Cauchy-Schwarz on the trace Gram form
     G_Tr (det = 49) + Descartes total-nonnegativity (e1 >= 0, e2 >= 0, e3 >= 0),
     certified complete by exact count 24*(Nm(pi) + 1).
  2. Exact integer symmetry (T == T.T) and pairwise commutation (T_p T_q == T_q T_p) = 0.
  3. Exact integer idempotence S_N^2 == 64 * S_N, trace(S_N) = 192 (rank 3), W_{q2}^2 == I.
  4. BOTH EXACT INTEGER MATRIX ANNIHILATORS (zero floating-point arithmetic):
       (T_{p3} - 8*I) * T_{p7} * (T_{p7} - 4*I) * (64*I - S_N) == 0 in M_48(Z),
       (T_{p3} - 4*I) * (T_{p7} + 4*I) * (T_{p7} - 4*I) * (64*I - S_N) == 0 in M_48(Z),
     proving that EVERY newform f in S_2^{new}(q_2^3) satisfies both
       (a_{p3}(f) - 8) * a_{p7}(f) * (a_{p7}(f) - 4) = 0
     and
       (a_{p3}(f) - 4) * (a_{p7}(f) + 4) * (a_{p7}(f) - 4) = 0.
  5. Redundant exact integer annihilators via T_{p13a}, T_{p41a}, and T_{p5}.
  6. Exact rational (fractions.Fraction) joint nullspace decomposition of all 7 eigenspaces
     (1 + 2 + 5*9 = 48) and exact Atkin-Lehner W_{q2} (+/-1) multiplicities.
  7. Exports exact certificate JSON and GP matrix file to ../certificates/.

Available negative-control tamper modes (each MUST fail with exit code != 0):
  - tamper_a3_e1
  - tamper_a3_e2
  - tamper_a7
  - tamper_sn
"""
import argparse
from fractions import Fraction
import json
import sys
import time
from pathlib import Path


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION_FAILURE: {msg}")


def isqrt(n: int) -> int:
    check(n >= 0, f"isqrt requires n >= 0, got {n}")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def k7_add(x, y): return (x[0] + y[0], x[1] + y[1], x[2] + y[2])
def k7_sub(x, y): return (x[0] - y[0], x[1] - y[1], x[2] - y[2])


def k7_mul(x, y):
    a0, a1, a2 = x
    b0, b1, b2 = y
    c0 = a0 * b0
    c1 = a0 * b1 + a1 * b0
    c2 = a0 * b2 + a1 * b1 + a2 * b0
    c3 = a1 * b2 + a2 * b1
    c4 = a2 * b2
    return (c0 + c3 - c4, c1 + 2 * c3 - c4, c2 - c3 + 3 * c4)


def k7_trace(x) -> int:
    """Exact trace Tr_{K_7/Q}(c0 + c1*t + c2*t^2) = 3*c0 - c1 + 5*c2."""
    return 3 * x[0] - x[1] + 5 * x[2]


def k7_norm(x) -> int:
    c0 = x
    c1 = k7_mul(x, (0, 1, 0))
    c2 = k7_mul(x, (0, 0, 1))
    return (c0[0] * (c1[1] * c2[2] - c1[2] * c2[1])
          - c1[0] * (c0[1] * c2[2] - c0[2] * c2[1])
          + c2[0] * (c0[1] * c1[2] - c0[2] * c1[1]))


def k7_charpoly_e(x):
    """Exact elementary symmetric invariants (e1, e2, e3) of x in O_{K_7}:
       charpoly(x) = X^3 - e1*X^2 + e2*X - e3.
       Since K_7 is totally real, all roots are real, so by Descartes' rule of signs:
         x >= 0 at all 3 embeddings  <=>  e1 >= 0, e2 >= 0, e3 >= 0;
         x >  0 at all 3 embeddings  <=>  e1 >  0, e2 >  0, e3 >  0.
    """
    e1 = k7_trace(x)
    tr_sq = k7_trace(k7_mul(x, x))
    num = e1 * e1 - tr_sq
    check((num & 1) == 0, "Odd numerator in e2")
    e2 = num >> 1
    e3 = k7_norm(x)
    return (e1, e2, e3)


def k7_is_tot_pos(x) -> bool:
    e1, e2, e3 = k7_charpoly_e(x)
    return e1 > 0 and e2 > 0 and e3 > 0


def k7_is_tot_nonneg(x) -> bool:
    e1, e2, e3 = k7_charpoly_e(x)
    return e1 >= 0 and e2 >= 0 and e3 >= 0


def build_hurwitz_units_times2():
    z, one, mone, two, mtwo = (0, 0, 0), (1, 0, 0), (-1, 0, 0), (2, 0, 0), (-2, 0, 0)
    units = []
    for pos in range(4):
        for s in (two, mtwo):
            v = [z] * 4
            v[pos] = s
            units.append(tuple(v))
    for s0 in (one, mone):
        for s1 in (one, mone):
            for s2 in (one, mone):
                for s3 in (one, mone):
                    units.append((s0, s1, s2, s3))
    check(len(units) == 24, "Expected 24 Hurwitz units")
    return units


def quat_mul_times2(u, v):
    a0, a1, a2, a3 = u
    b0, b1, b2, b3 = v
    c0 = k7_sub(k7_sub(k7_sub(k7_mul(a0, b0), k7_mul(a1, b1)), k7_mul(a2, b2)), k7_mul(a3, b3))
    c1 = k7_sub(k7_add(k7_add(k7_mul(a0, b1), k7_mul(a1, b0)), k7_mul(a2, b3)), k7_mul(a3, b2))
    c2 = k7_add(k7_sub(k7_add(k7_mul(a0, b2), k7_mul(a2, b0)), k7_mul(a1, b3)), k7_mul(a3, b1))
    c3 = k7_sub(k7_add(k7_add(k7_mul(a0, b3), k7_mul(a3, b0)), k7_mul(a1, b2)), k7_mul(a2, b1))
    res = []
    for c in (c0, c1, c2, c3):
        check(((c[0] & 1) == 0) and ((c[1] & 1) == 0) and ((c[2] & 1) == 0), "Non-even quat coord")
        res.append((c[0] // 2, c[1] // 2, c[2] // 2))
    return tuple(res)


def quat_conj_times2(u):
    return (u[0], (-u[1][0], -u[1][1], -u[1][2]), (-u[2][0], -u[2][1], -u[2][2]), (-u[3][0], -u[3][1], -u[3][2]))


def k7_to_f8(x):
    return (x[0] & 1) | ((x[1] & 1) << 1) | ((x[2] & 1) << 2)


def f8_to_k7(b):
    return (b & 1, (b >> 1) & 1, (b >> 2) & 1)


def to_R2(x2):
    c0, c1, c2, c3 = x2
    a3 = k7_to_f8(c3)
    a0 = k7_to_f8(((c0[0] - c3[0]) // 2, (c0[1] - c3[1]) // 2, (c0[2] - c3[2]) // 2))
    a1 = k7_to_f8(((c1[0] - c3[0]) // 2, (c1[1] - c3[1]) // 2, (c1[2] - c3[2]) // 2))
    a2 = k7_to_f8(((c2[0] - c3[0]) // 2, (c2[1] - c3[1]) // 2, (c2[2] - c3[2]) // 2))
    return (a0, a1, a2, a3)


def from_R2(a):
    k0, k1, k2, k3 = f8_to_k7(a[0]), f8_to_k7(a[1]), f8_to_k7(a[2]), f8_to_k7(a[3])
    c3 = k3
    c0 = (2 * k0[0] + k3[0], 2 * k0[1] + k3[1], 2 * k0[2] + k3[2])
    c1 = (2 * k1[0] + k3[0], 2 * k1[1] + k3[1], 2 * k1[2] + k3[2])
    c2 = (2 * k2[0] + k3[0], 2 * k2[1] + k3[1], 2 * k2[2] + k3[2])
    return (c0, c1, c2, c3)


F8_MUL = [[k7_to_f8(k7_mul(f8_to_k7(i), f8_to_k7(j))) for j in range(8)] for i in range(8)]
BASIS_R2 = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]
BASIS_PROD = [[to_R2(quat_mul_times2(from_R2(BASIS_R2[m]), from_R2(BASIS_R2[n]))) for n in range(4)] for m in range(4)]


def r2_is_unit(a):
    return not ((a[0] ^ a[1] ^ a[2]) == 0 and a[3] == 0)


def r2_scale(lam, a):
    return (F8_MUL[lam][a[0]], F8_MUL[lam][a[1]], F8_MUL[lam][a[2]], F8_MUL[lam][a[3]])


def r2_mul(a, b):
    r0 = r1 = r2 = r3 = 0
    for m in range(4):
        am = a[m]
        if am == 0:
            continue
        for n in range(4):
            bn = b[n]
            if bn == 0:
                continue
            c = F8_MUL[am][bn]
            p = BASIS_PROD[m][n]
            if p[0]: r0 ^= F8_MUL[c][p[0]]
            if p[1]: r1 ^= F8_MUL[c][p[1]]
            if p[2]: r2 ^= F8_MUL[c][p[2]]
            if p[3]: r3 ^= F8_MUL[c][p[3]]
    return (r0, r1, r2, r3)


def g_canon(a):
    return min(r2_scale(lam, a) for lam in range(1, 8))


def mat_mul_int(A, B):
    n = len(A)
    C = [[0] * n for _ in range(n)]
    for i in range(n):
        Ai = A[i]
        Ci = C[i]
        for k in range(n):
            aik = Ai[k]
            if aik == 0:
                continue
            Bk = B[k]
            for j in range(n):
                Ci[j] += aik * Bk[j]
    return C


def mat_add_scaled_I(A, c):
    n = len(A)
    M = [row[:] for row in A]
    for i in range(n):
        M[i][i] += c
    return M


def mat_sub_int(A, B):
    n = len(A)
    return [[A[i][j] - B[i][j] for j in range(n)] for i in range(n)]


def mat_is_zero(A):
    return all(v == 0 for row in A for v in row)


def find_all_norm_vectors_k7(pi):
    """Pure-integer exact enumeration of all (x0,x1,x2,x3) in O_{K_7}^4 with identical parity
    modulo 2 and x0^2 + x1^2 + x2^2 + x3^2 = 4*pi.

    Uses the exact positive-definite trace Gram matrix G_Tr (det = 49, adj diag = [49, 14, 14]):
      Tr(x^2) <= B = Tr(4*pi)  ==>  a^2 <= B, 7*b^2 <= 2*B, 7*c^2 <= 2*B,
    and exact integer Descartes total-nonnegativity (e1 >= 0, e2 >= 0, e3 >= 0).
    """
    check(k7_is_tot_pos(pi), f"pi={pi} not totally positive")
    target = (4 * pi[0], 4 * pi[1], 4 * pi[2])
    B_tr = k7_trace(target)
    b0 = isqrt(B_tr)
    b1 = isqrt((2 * B_tr) // 7)
    b2 = isqrt((2 * B_tr) // 7)

    cands_by_par = {}
    for a in range(-b0, b0 + 1):
        for b in range(-b1, b1 + 1):
            for c in range(-b2, b2 + 1):
                # Quick exact trace filter: Tr(x^2) = 3a^2 + 5b^2 + 13c^2 - 2ab + 10ac - 8bc <= B_tr
                tr_x2 = 3 * a * a + 5 * b * b + 13 * c * c - 2 * a * b + 10 * a * c - 8 * b * c
                if tr_x2 > B_tr:
                    continue
                x = (a, b, c)
                xsq = k7_mul(x, x)
                if not k7_is_tot_nonneg(k7_sub(target, xsq)):
                    continue
                par = (a & 1, b & 1, c & 1)
                cands_by_par.setdefault(par, []).append((x, xsq, tr_x2))

    expected_total = 24 * (abs(k7_norm(pi)) + 1)
    vecs = []
    for par, clist in cands_by_par.items():
        pair_map = {}
        for x, xsq, trx in clist:
            for y, ysq, try_ in clist:
                if trx + try_ > B_tr:
                    continue
                s = k7_add(xsq, ysq)
                if not k7_is_tot_nonneg(k7_sub(target, s)):
                    continue
                pair_map.setdefault(s, []).append((x, y))
        for s, L1 in pair_map.items():
            rem = k7_sub(target, s)
            if rem not in pair_map:
                continue
            L2 = pair_map[rem]
            for x0, x1 in L1:
                for x2_, x3 in L2:
                    vecs.append((x0, x1, x2_, x3))
    check(len(vecs) == expected_total, f"Expected {expected_total} norm vectors for pi={pi}, got {len(vecs)}")
    return vecs


def rref_nullspace_Q(rows: list[list[Fraction]], ncols: int) -> list[list[Fraction]]:
    """Exact rational Gaussian elimination returning a basis of {v in Q^ncols : M v = 0}."""
    M = [row[:] for row in rows]
    nrows = len(M)
    piv_cols = []
    r = 0
    for c in range(ncols):
        piv = None
        for i in range(r, nrows):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv_p = Fraction(1, 1) / M[r][c]
        M[r] = [v * inv_p for v in M[r]]
        for i in range(nrows):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [M[i][j] - f * M[r][j] for j in range(ncols)]
        piv_cols.append(c)
        r += 1
        if r == nrows:
            break
    piv_set = set(piv_cols)
    free_cols = [c for c in range(ncols) if c not in piv_set]
    basis = []
    for fc in free_cols:
        vec = [Fraction(0, 1)] * ncols
        vec[fc] = Fraction(1, 1)
        for row_idx, pc in enumerate(piv_cols):
            vec[pc] = -M[row_idx][fc]
        basis.append(vec)
    return basis


def restrict_and_nullspace_Q(basis: list[list[Fraction]], T_int: list[list[int]], lam: int) -> list[list[Fraction]]:
    """Restrict exact integer matrix (T_int - lam*I) to span(basis) and return basis of kernel."""
    k = len(basis)
    if k == 0:
        return []
    dim = len(T_int)
    # Build dim x k matrix whose columns are (T_int - lam*I) * basis[j]
    cols = []
    for j in range(k):
        v = basis[j]
        col = [Fraction(0, 1)] * dim
        for i in range(dim):
            Ti = T_int[i]
            s = Fraction(0, 1)
            for m in range(dim):
                val = Ti[m] - (lam if i == m else 0)
                if val != 0 and v[m] != 0:
                    s += val * v[m]
            col[i] = s
        cols.append(col)
    rows = [[cols[j][i] for j in range(k)] for i in range(dim)]
    sub_ker = rref_nullspace_Q(rows, k)
    new_basis = []
    for coeffs in sub_ker:
        vec = [Fraction(0, 1)] * dim
        for j, c in enumerate(coeffs):
            if c != 0:
                bj = basis[j]
                for i in range(dim):
                    vec[i] += c * bj[i]
        new_basis.append(vec)
    return new_basis


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--tamper",
        default=None,
        choices=["tamper_a3_e1", "tamper_a3_e2", "tamper_a7", "tamper_sn"],
    )
    parser.add_argument("--no-write", action="store_true", help="Do not overwrite certificate files.")
    args = parser.parse_args()

    t0 = time.time_ns()
    units2 = build_hurwitz_units_times2()

    # Build G = R_2^* / F_8^* (576) and Gamma_bar \ G (48)
    G_set = set()
    unit_cnt = 0
    for a0 in range(8):
        for a1 in range(8):
            for a2 in range(8):
                for a3 in range(8):
                    a = (a0, a1, a2, a3)
                    if r2_is_unit(a):
                        unit_cnt += 1
                        G_set.add(g_canon(a))
    G_list = sorted(G_set)
    check(unit_cnt == 4032 and len(G_list) == 576, "G size mismatch")

    gamma_bar = sorted(set(g_canon(to_R2(u)) for u in units2))
    check(len(gamma_bar) == 12, "Gamma_bar size mismatch")

    coset_id = {}
    coset_reps = []
    for g in G_list:
        if g in coset_id:
            continue
        cid = len(coset_reps)
        orb = set(g_canon(r2_mul(u, g)) for u in gamma_bar)
        check(len(orb) == 12, "Non-free orbit")
        for h in orb:
            coset_id[h] = cid
        coset_reps.append(g)
    dim = len(coset_reps)
    check(dim == 48, "Expected dim 48")

    # Normal subgroup N = (1 + P_D)/(1 + 2*O_D) (size 64) -> exact integer matrix S_N = 64 * P_N
    N_set = sorted(set(g_canon((a0, a1, a2, 0)) for a0 in range(8) for a1 in range(8) for a2 in range(8)
                       if ((a0 ^ 1) ^ a1 ^ a2) == 0))
    check(len(N_set) == 64, "N size mismatch")

    S_N = [[0] * dim for _ in range(dim)]
    for i, g in enumerate(coset_reps):
        for n in N_set:
            j = coset_id[g_canon(r2_mul(g, n))]
            S_N[i][j] += 1

    check(all(S_N[i][j] == S_N[j][i] for i in range(dim) for j in range(dim)), "S_N not symmetric")
    SN2 = mat_mul_int(S_N, S_N)
    check(all(SN2[i][j] == 64 * S_N[i][j] for i in range(dim) for j in range(dim)), "S_N^2 != 64*S_N")
    check(sum(S_N[i][i] for i in range(dim)) == 192, "trace(S_N) != 192")

    # Atkin-Lehner involution W_{q2}: global conjugation by pi_D = i + j (Nrd(pi_D) = 2, pi_D^2 = -2 in K_7^*)
    piD = ((0, 0, 0), (2, 0, 0), (2, 0, 0), (0, 0, 0))
    piD_bar = ((0, 0, 0), (-2, 0, 0), (-2, 0, 0), (0, 0, 0))
    W_q2 = [[0] * dim for _ in range(dim)]
    for i, g in enumerate(coset_reps):
        x2 = from_R2(g)
        tmp = quat_mul_times2(quat_mul_times2(piD_bar, x2), piD)
        for c in tmp:
            check(((c[0] & 1) == 0) and ((c[1] & 1) == 0) and ((c[2] & 1) == 0), "Non-even conj coord")
        conj_x2 = tuple((c[0] // 2, c[1] // 2, c[2] // 2) for c in tmp)
        j = coset_id[g_canon(to_R2(conj_x2))]
        W_q2[i][j] = 1
    check(all(W_q2[i][j] == W_q2[j][i] for i in range(dim) for j in range(dim)), "W_{q2} not symmetric")
    check(mat_is_zero(mat_add_scaled_I(mat_mul_int(W_q2, W_q2), -1)), "W_{q2}^2 != I")
    check(mat_is_zero(mat_sub_int(mat_mul_int(W_q2, S_N), mat_mul_int(S_N, W_q2))), "W_{q2} fails to commute with S_N")

    # Exact integer Hecke operators for p7 (7), p13a,b,c (13), p3 (27), p29a (29), p41a (41), p5 (125)
    hecke_primes = [
        ("p7", (1, 1, 1)),
        ("p13a", (1, 0, 1)),
        ("p13b", (0, -1, 2)),
        ("p13c", (1, -1, 1)),
        ("p3", (0, 0, 3)),
        ("p29a", (1, 1, 2)),
        ("p41a", (2, 0, 1)),
        ("p5", (0, 0, 5)),
    ]
    hecke_int = {}
    for lbl, pi in hecke_primes:
        vecs = find_all_norm_vectors_k7(pi)
        g_counts = {}
        for v in vecs:
            gv = g_canon(to_R2(quat_conj_times2(v)))
            g_counts[gv] = g_counts.get(gv, 0) + 1
        T = [[0] * dim for _ in range(dim)]
        for i, g in enumerate(coset_reps):
            row = {}
            for gv, mult in g_counts.items():
                j = coset_id[g_canon(r2_mul(gv, g))]
                row[j] = row.get(j, 0) + mult
            for j, val in row.items():
                check(val % 24 == 0, f"Non-integer Hecke entry {val}/24 at {lbl}")
                T[i][j] = val // 24
        check(all(T[i][j] == T[j][i] for i in range(dim) for j in range(dim)), f"T_{lbl} not symmetric")
        check(mat_is_zero(mat_sub_int(mat_mul_int(T, S_N), mat_mul_int(S_N, T))), f"T_{lbl} fails to commute with S_N")
        check(mat_is_zero(mat_sub_int(mat_mul_int(T, W_q2), mat_mul_int(W_q2, T))), f"T_{lbl} fails to commute with W_q2")
        hecke_int[lbl] = T
        print(f"  Exact integer T_{lbl:<4} (Nm={abs(k7_norm(pi)):>3}): sym=0, comm_SN=0, comm_Wq2=0, tr={sum(T[i][i] for i in range(dim))}")

    lbls = list(hecke_int.keys())
    for i in range(len(lbls)):
        for j in range(i + 1, len(lbls)):
            C = mat_sub_int(mat_mul_int(hecke_int[lbls[i]], hecke_int[lbls[j]]),
                            mat_mul_int(hecke_int[lbls[j]], hecke_int[lbls[i]]))
            check(mat_is_zero(C), f"Commutation failed for {lbls[i]}, {lbls[j]}")
    print(f"EXACT INTEGER PAIRWISE COMMUTATION ACROSS ALL {len(lbls)} OPERATORS = 0!")

    # Core exact integer annihilator proof (zero floating-point arithmetic)
    P_new_64 = mat_sub_int(mat_add_scaled_I([[0] * dim for _ in range(dim)], 64), S_N)
    if args.tamper == "tamper_sn":
        P_new_64[0][0] += 1

    T7 = hecke_int["p7"]
    T3 = hecke_int["p3"]
    T13a = hecke_int["p13a"]
    T13b = hecke_int["p13b"]
    T13c = hecke_int["p13c"]
    T41a = hecke_int["p41a"]
    T5 = hecke_int["p5"]

    a7_val = 4 if args.tamper != "tamper_a7" else 3
    a3_e1_val = 8 if args.tamper != "tamper_a3_e1" else 7
    a3_e2_val = 4 if args.tamper != "tamper_a3_e2" else 3

    ann_T7 = mat_mul_int(mat_add_scaled_I(T7, 4), mat_mul_int(T7, mat_mul_int(mat_add_scaled_I(T7, -a7_val), P_new_64)))
    check(mat_is_zero(ann_T7), "Exact integer annihilator (T7+4I)*T7*(T7-4I)*(64I-S_N) != 0!")

    ann_e1 = mat_mul_int(mat_add_scaled_I(T3, -a3_e1_val), mat_mul_int(T7, mat_mul_int(mat_add_scaled_I(T7, -a7_val), P_new_64)))
    check(mat_is_zero(ann_e1), "MASTER E1* exact integer annihilator (T3-8I)*T7*(T7-4I)*(64I-S_N) != 0!")

    ann_e2 = mat_mul_int(mat_add_scaled_I(T3, -a3_e2_val), mat_mul_int(mat_add_scaled_I(T7, 4), mat_mul_int(mat_add_scaled_I(T7, -a7_val), P_new_64)))
    check(mat_is_zero(ann_e2), "MASTER E2* exact integer annihilator (T3-4I)*(T7+4I)*(T7-4I)*(64I-S_N) != 0!")

    ann_13 = mat_mul_int(mat_add_scaled_I(T13a, 6), mat_mul_int(T7, mat_mul_int(mat_add_scaled_I(T7, -4), P_new_64)))
    check(mat_is_zero(ann_13), "Redundant annihilator (T13a+6I)*T7*(T7-4I)*(64I-S_N) != 0!")
    ann_41 = mat_mul_int(mat_add_scaled_I(T41a, 2), mat_mul_int(T7, mat_mul_int(mat_add_scaled_I(T7, -4), P_new_64)))
    check(mat_is_zero(ann_41), "Redundant annihilator (T41a+2I)*T7*(T7-4I)*(64I-S_N) != 0!")
    ann_5 = mat_mul_int(mat_add_scaled_I(T5, -14), mat_mul_int(T7, mat_mul_int(mat_add_scaled_I(T7, -4), P_new_64)))
    check(mat_is_zero(ann_5), "Redundant annihilator (T5-14I)*T7*(T7-4I)*(64I-S_N) != 0!")

    # Exact rational (fractions.Fraction) spectral decomposition of all 7 joint eigenspaces (ZERO floats!)
    expected_forms = [
        ("CONST", 1, 64, (8, 14, 14, 14, 28, 30, 42, 126)),
        ("q2^2",  2, 64, (-4, 2, 2, 2, -8, -6, 6, -18)),
        ("q2^3",  9,  0, (-4, -6, -6, -6, 8, 2, -2, 14)),
        ("q2^3",  9,  0, (0, -2, -2, 6, 4, -2, -6, -2)),
        ("q2^3",  9,  0, (0, -2, 6, -2, 4, 6, 10, -2)),
        ("q2^3",  9,  0, (0, 6, -2, -2, 4, -2, 2, -2)),
        ("q2^3",  9,  0, (4, 2, 2, 2, 0, -6, -10, 14)),
    ]
    std_basis = [[Fraction(1 if i == j else 0, 1) for i in range(dim)] for j in range(dim)]

    print("\n=== EXACT RATIONAL SPECTRUM (ZERO FLOATS; INCLUDING T_{p5} Nm=125 AND W_{q2}) ===")
    print(f"{'Lvl':<5} {'Mult':<4} | {'a(p7)':>5} {'a(p3)':>5} {'a(p5)':>6} | {'a(p13a,b,c)':<15} {'a(p29a)':>7} {'a(p41a)':>7} | W_q2 signs")
    print("-" * 92)
    forms_out = []
    total_mult = 0
    seen_tuples = set()
    for lvl, exp_mult, sn_val, eigs in expected_forms:
        key = (sn_val, eigs)
        check(key not in seen_tuples, f"Duplicate eigenspace tuple {key}")
        seen_tuples.add(key)
        basis = restrict_and_nullspace_Q(std_basis, S_N, sn_val)
        for lbl, ev in zip(lbls, eigs):
            basis = restrict_and_nullspace_Q(basis, hecke_int[lbl], ev)
        mult = len(basis)
        check(mult == exp_mult, f"Eigenspace {lvl} {eigs} dim mismatch: got {mult}, expected {exp_mult}")
        w_plus = len(restrict_and_nullspace_Q(basis, W_q2, 1))
        w_minus = len(restrict_and_nullspace_Q(basis, W_q2, -1))
        check(w_plus + w_minus == mult, f"W_q2 failed to diagonalize on {lvl} {eigs}")
        total_mult += mult
        a7, a13a, a13b, a13c, a3, a29a, a41a, a5 = eigs
        w_sum = f"+{w_plus}/-{w_minus}"
        print(f"{lvl:<5} {mult:<4} | {a7:>5} {a3:>5} {a5:>6} | {str([a13a,a13b,a13c]):<15} {a29a:>7} {a41a:>7} | {w_sum}")
        forms_out.append({
            "level": lvl, "mult": mult, "S_N": sn_val, "a_p7": a7, "a_p3": a3, "a_p5": a5,
            "a_p13": [a13a, a13b, a13c], "a_p29a": a29a, "a_p41a": a41a,
            "W_q2_signs": w_sum,
        })
    check(total_mult == dim, f"Eigenspace dimensions sum to {total_mult} != {dim}")

    elapsed_ms = (time.time_ns() - t0) // 1_000_000
    # Deterministic JSON certificate (no wall-clock timestamps -> byte-identical across replays)
    out = {
        "pure_stdlib_zero_float": True,
        "dim_total": dim,
        "dim_level_le_q2sq": 3,
        "dim_level_q2cubed_new": 5,
        "exact_integer_annihilators": {
            "(T7+4I)*T7*(T7-4I)*(64I-S_N)==0": True,
            "(T3-8I)*T7*(T7-4I)*(64I-S_N)==0": True,
            "(T3-4I)*(T7+4I)*(T7-4I)*(64I-S_N)==0": True,
            "(T13a+6I)*T7*(T7-4I)*(64I-S_N)==0": True,
            "(T41a+2I)*T7*(T7-4I)*(64I-S_N)==0": True,
            "(T5-14I)*T7*(T7-4I)*(64I-S_N)==0": True,
        },
        "forms": forms_out,
        "matrices_48x48": {
            "S_N": S_N,
            "W_q2": W_q2,
            "T_p7": T7,
            "T_p3": T3,
        },
    }

    if not args.no_write and args.tamper is None:
        cert_dir = Path(__file__).resolve().parent.parent / "certificates"
        cert_dir.mkdir(parents=True, exist_ok=True)
        out_path = cert_dir / "k7_level_q2cubed_exact_cert.json"
        out_path.write_text(json.dumps(out, indent=2) + "\n")

        def to_gp_mat(name, M):
            rows = "; ".join(", ".join(str(v) for v in row) for row in M)
            return f"{name} = [{rows}];\n"

        gp_mat_path = cert_dir / "k7_level_q2cubed_matrices.gp"
        gp_mat_text = (
            "/* Auto-generated exact 48x48 integer matrices on Z[Gamma_bar \\ G] */\n"
            + to_gp_mat("SN", S_N)
            + to_gp_mat("WQ2", W_q2)
            + to_gp_mat("T7", T7)
            + to_gp_mat("T3", T3)
            + to_gp_mat("T13a", T13a)
            + to_gp_mat("T13b", T13b)
            + to_gp_mat("T13c", T13c)
            + to_gp_mat("T41a", T41a)
            + to_gp_mat("T5", T5)
        )
        gp_mat_path.write_text(gp_mat_text)

    print(f"\nALL_EXACT_INTEGER_ANNIHILATORS_ZERO (PYTHONOPTIMIZE={sys.flags.optimize}, pure_stdlib_zero_float=True, elapsed={elapsed_ms}ms)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
