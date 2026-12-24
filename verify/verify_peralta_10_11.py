#!/usr/bin/env python3
"""
Comprehensive independent verifier for the complete resolution of
Peralta & Saavedra Problem 10.11 (`prob:C1-udsp`, arXiv:2612.39683v1):
UDSP and the exact optimal modulus for the trace-class C_1(H).

Positive controls (all must PASS):
  P1. Exact SymPy verification of the exterior-square block identity
      Lambda^2(B) - Lambda^2(B - E) = (e_1 ^ D) (+) 0  for d = 3, 4.
  P2. Exact SymPy verification of the real C_1(R^2) optimality witness Q
      (Q^T Q = I_2, tr(Q(a - v)) = 2 cos(theta/2)) and the exact strict
      Pythagorean surplus 4 c^2 - 4(1 - s)^2 = 8 s(1 - s) > 0.
  P3. High-precision SVD verification (d = 2, 3, 4, 5; real & complex;
      random / rank-1 / nilpotent / zero; rho in {0, 0.3, 0.7, 1.0}):
        - identity (1): ||Y||_1^2 = ||Y||_2^2 + 2||Lambda^2 Y||_1
        - Lemma 1 (**): ||B-E||_1^2 <= ||B||_1^2 + 1 - 2 Re(beta) + 2||D||_1
        - sharp finite-norm bound: v in Sph^2(E) and
          ||a-v||_1^2 + ||a-E||_1^2 <= 2(1 + ||a||_1^2).
  P4. Dual witness Q on d = 2, 3, 4 (real & complex): ||Q|| <= 1 and
      Re tr(Q(a - v)) = sqrt(4 - eps^2) for every v = -Z^* P.
  P5. Infinite-dimensional weighted unilateral shift a = rho S diag(2^{-n})
      (D = 60): v_inf = -W_inf P in Sph^2(E), monotone trace-norm
      convergence v^(N) -> v_inf, and f^2 + eps^2 <= 2(1+rho^2) (+ tail).

Planted-error / hypothesis-drop controls (all must be DETECTED -> PASS):
  M1..M9  (see run_red_beam_controls).

Exit code 0 iff every positive check passes and every planted error is
detected.
"""
import math
import sys
import time
from itertools import combinations

import numpy as np
import sympy as sp

RNG = np.random.default_rng(20261225)
T0 = time.time()


def trace_norm(A):
    return float(np.linalg.svd(A, compute_uv=False).sum())


def wedge2_np(M):
    d = M.shape[0]
    pairs = list(combinations(range(d), 2))
    m = len(pairs)
    W = np.zeros((m, m), dtype=M.dtype)
    for a, (i, j) in enumerate(pairs):
        for b, (k, l) in enumerate(pairs):
            W[a, b] = M[i, k] * M[j, l] - M[i, l] * M[j, k]
    return W, pairs


def wedge2_sp(M):
    d = M.rows
    pairs = list(combinations(range(d), 2))
    m = len(pairs)
    W = sp.zeros(m, m)
    for a, (i, j) in enumerate(pairs):
        for b, (k, l) in enumerate(pairs):
            W[a, b] = M[i, k] * M[j, l] - M[i, l] * M[j, k]
    return W, pairs


def polar_unitary_np(M):
    """Finite-dim polar factor U (unitary when dim ker M = dim ker M^*)."""
    U, _, Vh = np.linalg.svd(M)
    return U @ Vh


def repaired_construct_v_findim(A):
    """Direct construction v = -U^* P with U = E (+) (-T^*), P = |a|/rho.
    The polar factor V of a is never extended to a unitary."""
    d = A.shape[0]
    rho = trace_norm(A)
    E = np.zeros((d, d), dtype=A.dtype)
    E[0, 0] = 1.0
    if rho == 0.0:
        return -E, np.eye(d, dtype=A.dtype)
    Ua, sa, Vha = np.linalg.svd(A)
    P = (Vha.conj().T * (sa / rho)) @ Vha
    M = A[1:, 1:]
    T = polar_unitary_np(M)          # M = T |M|
    U = np.zeros((d, d), dtype=A.dtype)
    U[0, 0] = 1.0
    U[1:, 1:] = -T.conj().T          # U = E (+) (-T^*); isometry fixing e_1
    v = -U.conj().T @ P
    return v, U


# ----------------------------------------------------------------------------
# Positive controls
# ----------------------------------------------------------------------------

def p1_sympy_wedge_block_identity():
    ok = True
    max_entries = 0
    for d in [3, 4]:
        B = sp.Matrix(d, d, lambda i, j: sp.Symbol(f"b_{i}_{j}"))
        E = sp.zeros(d, d)
        E[0, 0] = 1
        WB, pairs = wedge2_sp(B)
        WX, _ = wedge2_sp(B - E)
        Diff = WB - WX
        for a, (i, j) in enumerate(pairs):
            for b, (k, l) in enumerate(pairs):
                expected = B[j, l] if (i == 0 and k == 0) else 0
                if sp.expand(Diff[a, b] - expected) != 0:
                    ok = False
                max_entries += 1
    return ok, f"d=3,4: {max_entries} symbolic entries checked, exact 0 residual"


def p2_sympy_real_optimality_witness():
    theta, p, q = sp.symbols("theta p q", real=True)
    c, s = sp.cos(theta), sp.sin(theta)
    c2, s2 = sp.cos(theta / 2), sp.sin(theta / 2)
    ok_orth = True
    ok_tr = True
    for sigma in [1, -1]:
        e1 = sp.Matrix([1, 0])
        e2 = sp.Matrix([0, 1])
        u = sp.Matrix([c, s])
        a = u * e1.T
        Z = sp.Matrix([[1, 0], [0, sigma]])
        P = sp.Matrix([[p, q], [q, 1 - p]])
        v = -Z.T * P
        Q = c2 * Z + s2 * (e1 * e2.T - (Z * e2) * e1.T)
        if sp.trigsimp(sp.expand(Q.T * Q - sp.eye(2))) != sp.zeros(2, 2):
            ok_orth = False
        if sp.trigsimp(sp.expand((Q * (a - v)).trace() - 2 * c2)) != 0:
            ok_tr = False
    # exact strict Pythagorean surplus: 4 c2^2 - 4(1 - s2)^2 = 8 s2 (1 - s2)
    x = sp.Symbol("x", real=True)
    surplus = sp.expand(4 * (1 - x**2) - 4 * (1 - x) ** 2 - 8 * x * (1 - x))
    ok_pyth = surplus == 0
    ok = ok_orth and ok_tr and ok_pyth
    return ok, f"Q^T Q=I: {ok_orth}, tr(Q(a-v))=2c2: {ok_tr}, surplus identity: {ok_pyth}"


def p3_svd_finitedim():
    max_err_id1 = 0.0
    max_viol_ss = -1e9
    max_viol_main = -1e9
    max_sph_err = 0.0
    n_cases = 0
    n_mats = 0
    for is_complex in [False, True]:
        dt = np.complex128 if is_complex else np.float64
        for d in [2, 3, 4, 5]:
            mats = []
            for _ in range(30):
                M = RNG.normal(size=(d, d)) + (1j * RNG.normal(size=(d, d)) if is_complex else 0.0)
                mats.append(M)
            for _ in range(10):
                u = RNG.normal(size=(d, 1)) + (1j * RNG.normal(size=(d, 1)) if is_complex else 0.0)
                w = RNG.normal(size=(d, 1)) + (1j * RNG.normal(size=(d, 1)) if is_complex else 0.0)
                mats.append(u @ w.conj().T)
            for _ in range(10):
                M = np.triu(RNG.normal(size=(d, d)) + (1j * RNG.normal(size=(d, d)) if is_complex else 0.0), k=1)
                mats.append(M)
            mats.append(np.zeros((d, d), dtype=dt))
            E = np.zeros((d, d), dtype=dt)
            E[0, 0] = 1.0
            for M in mats:
                n_mats += 1
                tnM = trace_norm(M)
                hs2M = float(np.sum(np.abs(M) ** 2))
                W2M, _ = wedge2_np(M)
                max_err_id1 = max(max_err_id1, abs(tnM**2 - (hs2M + 2.0 * trace_norm(W2M))))
                lhs_ss = trace_norm(M - E) ** 2
                rhs_ss = tnM**2 + 1.0 - 2.0 * np.real(M[0, 0]) + 2.0 * trace_norm(M[1:, 1:])
                max_viol_ss = max(max_viol_ss, lhs_ss - rhs_ss)
                rho_targets = [0.0] if tnM == 0.0 else [0.3, 0.7, 1.0]
                for rho_target in rho_targets:
                    A = np.zeros_like(M) if tnM == 0.0 else (rho_target / tnM) * M
                    rho = trace_norm(A)
                    v, _ = repaired_construct_v_findim(A)
                    max_sph_err = max(max_sph_err,
                                      abs(trace_norm(v) - 1.0),
                                      abs(trace_norm(E - v) - 2.0))
                    f = trace_norm(A - v)
                    eps0 = trace_norm(A - E)
                    main_viol = (f**2 + eps0**2) - 2.0 * (1.0 + rho**2)
                    max_viol_main = max(max_viol_main, main_viol)
                    n_cases += 1
    ok = (max_err_id1 < 1e-11 and max_viol_ss < 1e-11 and
          max_viol_main < 1e-11 and max_sph_err < 1e-11)
    return ok, (f"{n_mats} matrices / {n_cases} normalized cases; "
                f"id1_err={max_err_id1:.2e}, viol(** )={max_viol_ss:.2e}, "
                f"sph_err={max_sph_err:.2e}, viol_main={max_viol_main:.2e}")


def p4_dual_witness_Q():
    max_Q_excess = -1e9
    max_tr_err = 0.0
    min_duality_slack = 1e9
    for is_complex in [False, True]:
        dt = np.complex128 if is_complex else np.float64
        for d in [2, 3, 4]:
            for theta in [0.3, 1.0, 2.0, 2.7]:
                e1 = np.zeros(d, dtype=dt); e1[0] = 1.0
                e2 = np.zeros(d, dtype=dt); e2[1] = 1.0
                u = math.cos(theta) * e1 + math.sin(theta) * e2
                A = np.outer(u, e1.conj())
                c2, s2 = math.cos(theta / 2.0), math.sin(theta / 2.0)
                for _ in range(12):
                    X = RNG.normal(size=(d - 1, d - 1)) + (1j * RNG.normal(size=(d - 1, d - 1)) if is_complex else 0.0)
                    U2, _, Vh2 = np.linalg.svd(X)
                    Z2 = U2 @ Vh2
                    Z = np.zeros((d, d), dtype=dt)
                    Z[0, 0] = 1.0
                    Z[1:, 1:] = Z2
                    Y = RNG.normal(size=(d, d)) + (1j * RNG.normal(size=(d, d)) if is_complex else 0.0)
                    P = Y @ Y.conj().T
                    P /= np.trace(P).real
                    v = -Z.conj().T @ P
                    Ze2 = Z @ e2
                    Q = c2 * Z + s2 * (np.outer(e1, e2.conj()) - np.outer(Ze2, e1.conj()))
                    max_Q_excess = max(max_Q_excess, float(np.linalg.svd(Q, compute_uv=False)[0]) - 1.0)
                    tr_q = float(np.real(np.trace(Q @ (A - v))))
                    max_tr_err = max(max_tr_err, abs(tr_q - 2.0 * c2))
                    min_duality_slack = min(min_duality_slack, trace_norm(A - v) - 2.0 * c2)
    ok = max_Q_excess < 1e-12 and max_tr_err < 1e-12 and min_duality_slack > -1e-10
    return ok, (f"max(||Q||-1)={max_Q_excess:.2e}, "
                f"max|Re tr Q(a-v)-sqrt(4-eps^2)|={max_tr_err:.2e}, "
                f"min(||a-v||_1-2c2)={min_duality_slack:.2e}")


def p5_infinite_shift():
    D = 60
    p = np.array([2.0 ** (-k) for k in range(1, D + 1)])
    p /= p.sum()
    S = np.zeros((D + 1, D + 1))
    for k in range(D):
        S[k + 1, k] = 1.0
    P = np.diag(np.concatenate([p, [0.0]]))
    E = np.zeros((D + 1, D + 1)); E[0, 0] = 1.0
    ok = True
    details = []
    for rho in [0.5, 1.0]:
        A = rho * (S @ P)
        W_inf = np.zeros((D + 1, D + 1))
        W_inf[0, 0] = 1.0
        for k in range(1, D):
            W_inf[k + 1, k] = -1.0
        v_inf = -W_inf @ P
        if abs(trace_norm(v_inf) - 1.0) > 1e-11 or abs(trace_norm(E - v_inf) - 2.0) > 1e-11:
            ok = False
        f_inf = trace_norm(A - v_inf)
        eps_inf = trace_norm(A - E)
        if f_inf**2 + eps_inf**2 > 2.0 * (1.0 + rho**2) + 1e-11:
            ok = False
        f_prev = None
        dist_list = []
        for N in [5, 15, 30, 50]:
            U2 = np.zeros((D, D))
            for k in range(1, N + 1):
                U2[k - 1, k] = -1.0
            U2[N, 0] = -1.0
            for j in range(N + 1, D):
                U2[j, j] = -1.0
            if not np.allclose(U2.T @ U2, np.eye(D), atol=1e-12):
                ok = False
            UN = np.zeros((D + 1, D + 1)); UN[0, 0] = 1.0; UN[1:, 1:] = U2
            vN = -UN.T @ P
            dist = trace_norm(vN - v_inf)
            dist_list.append(dist)
            fN = trace_norm(A - vN)
            tail = rho * float(p[N + 1:].sum())
            # provisional bound with tail; plus exact convergence of a-v
            if fN**2 + eps_inf**2 > 2.0 * (1.0 + rho**2) + 4.0 * tail + 1e-10:
                ok = False
            if f_prev is not None and fN > f_prev + 1e-12:
                ok = False
            f_prev = fN
        if any(dist_list[i + 1] > dist_list[i] + 1e-12 for i in range(len(dist_list) - 1)):
            ok = False
        if dist_list[-1] > 1e-10:
            ok = False
        details.append(f"rho={rho}: dist(v^(N),v_inf) at N=5,15,30,50 = "
                       + ",".join(f"{x:.2e}" for x in dist_list) + f", f^2+eps^2={f_inf**2+eps_inf**2:.6f}")
    return ok, "; ".join(details)


# ----------------------------------------------------------------------------
# Red-Beam planted-error / hypothesis-drop controls
# ----------------------------------------------------------------------------

def run_red_beam_controls():
    E2 = np.array([[1.0, 0.0], [0.0, 0.0]])
    ctrl = {}

    # M1: drop 2||D||_1 in (**); sound (**) holds with equality on diag(-1,1)
    B = np.diag([-1.0, 1.0])
    lhs = trace_norm(B - E2) ** 2                              # (2+1)^2 = 9
    rhs_sound = trace_norm(B) ** 2 + 1.0 - 2.0 * B[0, 0] + 2.0 * trace_norm(B[1:, 1:])  # 4+1+2+2=9
    rhs_nod = rhs_sound - 2.0 * trace_norm(B[1:, 1:])          # 7 < 9
    ctrl["M1_drop_2D_in_starstar"] = (abs(lhs - rhs_sound) < 1e-12 and lhs > rhs_nod + 1e-9)

    # M2: wrong coefficient 1*||D||_1 instead of 2*||D||_1 -> 8 < 9
    rhs_1d = rhs_nod + trace_norm(B[1:, 1:])
    ctrl["M2_wrong_coeff_1D_in_starstar"] = (abs(lhs - rhs_sound) < 1e-12 and lhs > rhs_1d + 1e-9)

    # M3: wrong sign +2 Re beta instead of -2 Re beta on diag(-1,0)
    B3 = np.diag([-1.0, 0.0])
    lhs3 = trace_norm(B3 - E2) ** 2                            # 4
    rhs3_sound = trace_norm(B3) ** 2 + 1.0 - 2.0 * B3[0, 0]    # 4
    rhs3_bad = trace_norm(B3) ** 2 + 1.0 + 2.0 * B3[0, 0]      # 0
    ctrl["M3_wrong_sign_beta_in_starstar"] = (abs(lhs3 - rhs3_sound) < 1e-12 and lhs3 > rhs3_bad + 1e-9)

    # M4: wrong sign in wedge block identity on B = I_3
    B4 = np.eye(3); E3 = np.diag([1.0, 0.0, 0.0])
    Diff4 = wedge2_np(B4)[0] - wedge2_np(B4 - E3)[0]
    D4 = B4[1:, 1:]
    ctrl["M4_wrong_sign_wedge_block"] = (np.allclose(Diff4[:2, :2], D4) and
                                         not np.allclose(Diff4[:2, :2], -D4))

    # M5: hypothesis D <= 0 violated (D = +1) -> f^2 + eps^2 = 8 > 4;
    #     sound hypothesis D <= 0 (D = -1) gives f^2 + eps^2 = 4 <= 4.
    A5 = np.diag([0.0, 1.0]); v5 = -np.diag([0.0, 1.0])
    f5 = trace_norm(A5 - v5); eps5 = trace_norm(A5 - E2)
    A5s = np.diag([0.0, -1.0]); v5s = -np.diag([0.0, 1.0])
    f5s = trace_norm(A5s - v5s); eps5s = trace_norm(A5s - E2)
    ctrl["M5_D_positive_violates_bound"] = (f5**2 + eps5**2 > 4.0 + 1e-9 and
                                             f5s**2 + eps5s**2 <= 4.0 + 1e-9)

    # M6: hypothesis U e_1 = e_1 dropped (swap U) -> v not in Sph^2(E)
    P6 = E2.copy()
    U6 = np.array([[0.0, 1.0], [1.0, 0.0]])
    v6 = -U6.T @ P6
    v6_ok = -E2
    ctrl["M6_Ue1_neq_e1_fails_Sph2"] = (abs(trace_norm(E2 - v6) - 2.0) > 1e-2 and
                                         abs(trace_norm(E2 - v6_ok) - 2.0) < 1e-12)

    # M7: hypothesis rho <= 1 dropped (rho = 1.2) -> f^2 + eps^2 > 4
    A7 = np.diag([1.2, 0.0]); v7 = -E2
    f7 = trace_norm(A7 - v7); eps7 = trace_norm(A7 - E2)
    A7s = np.diag([1.0, 0.0]); v7s = -E2
    f7s = trace_norm(A7s - v7s); eps7s = trace_norm(A7s - E2)
    ctrl["M7_rho_gt_1_violates_4"] = (f7**2 + eps7**2 > 4.0 + 1e-9 and
                                      f7s**2 + eps7s**2 <= 4.0 + 1e-9)

    # M8: false claim that real C_1(R^2) satisfies the real ell_1 modulus
    #     ||a - v|| <= 2 - eps; true inf is sqrt(4 - eps^2) > 2 - eps.
    theta = math.pi / 2.0
    A8 = np.array([[0.0, 0.0], [1.0, 0.0]])
    eps8 = trace_norm(A8 - E2)                                 # sqrt(2)
    min_d = 10.0
    for sig in [1.0, -1.0]:
        for p_val in np.linspace(0.0, 1.0, 201):
            qmax = math.sqrt(max(0.0, p_val * (1.0 - p_val)))
            for t in np.linspace(-1.0, 1.0, 51):
                q_val = t * qmax
                P8 = np.array([[p_val, q_val], [q_val, 1.0 - p_val]])
                v8 = -np.diag([1.0, sig]) @ P8
                min_d = min(min_d, trace_norm(A8 - v8))
    target = math.sqrt(4.0 - eps8**2)
    ctrl["M8_real_ell1_modulus_fails_C1_R2"] = (
        min_d >= target - 1e-5 and
        min_d > (2.0 - eps8) + 0.5 and
        abs(min_d - target) < 1e-5
    )

    # M9: counterexample to the false "dim ker M = dim ker M*" lemma in ell_2:
    #     P = diag(0, 2^{-1}, 2^{-2}, ...), w = c sum_{n>=1} (1/n) e_n,
    #     M = (I-E) P W_0 with W_0 e_0 = w.  Then M is injective but
    #     M^* w = 0 (w in ker M^*), and ||P^{-1} w|| = infinity.
    N_trunc = 80
    p_vec = np.array([0.0] + [2.0 ** (-n) for n in range(1, N_trunc)])
    p_vec[1:] /= p_vec[1:].sum()
    w_vec = np.array([0.0] + [1.0 / n for n in range(1, N_trunc)])
    w_vec /= np.linalg.norm(w_vec)
    e0 = np.zeros(N_trunc); e0[0] = 1.0
    diff = e0 - w_vec
    W0 = np.eye(N_trunc) - np.outer(diff, diff)
    P_mat = np.diag(p_vec)
    M_mat = (W0.T @ P_mat)[1:, 1:]
    Mstar_w_norm = float(np.linalg.norm(M_mat.T @ w_vec[1:]))
    pinv_w_norm = float(np.linalg.norm(w_vec[1:] / p_vec[1:]))
    # positive control: finite 2x2 diagonal kernels have equal dimension
    Mpos = np.diag([1.0, 0.0])
    ctrl["M9_lemma2_false_in_ell2_counterexample"] = (
        np.allclose(W0.T @ W0, np.eye(N_trunc), atol=1e-12) and
        Mstar_w_norm < 1e-14 and pinv_w_norm > 1e15 and
        np.linalg.matrix_rank(Mpos) == 1
    )
    return ctrl


def main():
    print("=" * 78)
    print("PERALTA & SAAVEDRA PROBLEM 10.11 (prob:C1-udsp) — INDEPENDENT VERIFIER")
    print("=" * 78)
    print("\n=== POSITIVE CONTROLS (all must PASS) ===")
    pos = {}
    ok, msg = p1_sympy_wedge_block_identity(); pos["P1_sympy_wedge_block_identity_d3_d4"] = ok
    print(f"  [{'PASS' if ok else 'FAIL'}] P1 {msg}")
    ok, msg = p2_sympy_real_optimality_witness(); pos["P2_sympy_real_C1_R2_optimality_witness"] = ok
    print(f"  [{'PASS' if ok else 'FAIL'}] P2 {msg}")
    ok, msg = p3_svd_finitedim(); pos["P3_svd_id1_starstar_main_d2_to_d5"] = ok
    print(f"  [{'PASS' if ok else 'FAIL'}] P3 {msg}")
    ok, msg = p4_dual_witness_Q(); pos["P4_dual_witness_Q_d2_to_d4_real_complex"] = ok
    print(f"  [{'PASS' if ok else 'FAIL'}] P4 {msg}")
    ok, msg = p5_infinite_shift(); pos["P5_infinite_dim_weighted_shift_D60"] = ok
    print(f"  [{'PASS' if ok else 'FAIL'}] P5 {msg}")

    print("\n=== RED-BEAM PLANTED-ERROR / HYPOTHESIS-DROP CONTROLS (all must be DETECTED) ===")
    ctrl = run_red_beam_controls()
    for k, detected in ctrl.items():
        print(f"  [{'PASS (DETECTED)' if detected else 'FAIL'}] {k}")

    all_ok = all(pos.values()) and all(ctrl.values())
    print("\n" + "=" * 78)
    print(f"SUMMARY: {sum(pos.values())}/{len(pos)} positive controls passed; "
          f"{sum(ctrl.values())}/{len(ctrl)} planted errors detected; "
          f"elapsed {time.time() - T0:.2f}s")
    print("VERDICT:", "PASS — ALL CHECKS SUCCEEDED" if all_ok else "FAIL")
    print("=" * 78)
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
