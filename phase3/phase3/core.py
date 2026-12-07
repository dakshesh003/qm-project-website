"""Core numerical solvers for Phase 3 Computational Quantum Mechanics."""

import math
import numpy as np


def scatter_discrete_dispersion(E: float, dx: float, V: np.ndarray):
    """Exact O(N) backward transfer recurrence under lattice dispersion 2*dx^2*E = 2 - 2*cos(theta)."""
    N = len(V)
    arg = 1.0 - E * dx * dx
    if arg <= -1.0 or arg >= 1.0:
        raise ValueError(f"E={E} outside lattice propagation band [0, {2.0 / (dx * dx):.4f}]")
    theta = math.acos(arg)
    exp_ip = complex(math.cos(theta), math.sin(theta))
    exp_im = complex(math.cos(theta), -math.sin(theta))

    psi = np.zeros(N, dtype=np.complex128)
    psi[N - 1] = 1.0 + 0.0j
    psi[N - 2] = exp_im

    coef_arr = 2.0 + 2.0 * (dx * dx) * (V - E)
    for j in range(N - 2, 0, -1):
        psi[j - 1] = coef_arr[j] * psi[j] - psi[j + 1]

    denom = 2.0j * math.sin(theta)
    A = (psi[1] - psi[0] * exp_im) / denom
    B = (psi[0] * exp_ip - psi[1]) / denom

    inv_A2 = 1.0 / (abs(A) ** 2)
    T = float(inv_A2)
    R = float((abs(B) ** 2) * inv_A2)
    W = np.imag(np.conj(psi[:-1]) * psi[1:])
    wronskian_drift = float(np.max(np.abs(W - W[0])))
    return T, R, wronskian_drift, A, B, psi


def scatter_s_matrix_redheffer(E: float, dx: float, V: np.ndarray):
    """Unconditionally stable Redheffer star-product S-matrix under lattice dispersion.

    Composes single-site scattering matrices S_j via S_A * S_B without exponential
    overflow/underflow in float64 even when T ~ 10^{-48} or smaller.
    """
    arg = 1.0 - E * dx * dx
    if arg <= -1.0 or arg >= 1.0:
        raise ValueError(f"E={E} outside lattice propagation band [0, {2.0 / (dx * dx):.4f}]")
    theta = math.acos(arg)
    eip = complex(math.cos(theta), math.sin(theta))
    eip2 = eip * eip
    two_i_sin = complex(0.0, 2.0 * math.sin(theta))

    # Identity S-matrix: [rL, tRL; tLR, rR] = [0, 1; 1, 0]
    rL, tRL, tLR, rR = 0.0j, 1.0 + 0.0j, 1.0 + 0.0j, 0.0j
    for vj in V:
        uj = 2.0 * (dx * dx) * float(vj)
        denom_j = two_i_sin - uj
        rj = uj / denom_j
        tj = two_i_sin / denom_j

        rL_b = rj
        tLR_b = tj * eip
        tRL_b = tj * eip
        rR_b = rj * eip2

        inv_rl = 1.0 / (1.0 - rR * rL_b)
        inv_lr = 1.0 / (1.0 - rL_b * rR)
        new_rL = rL + tRL * rL_b * inv_rl * tLR
        new_tLR = tLR_b * inv_rl * tLR
        new_tRL = tRL * inv_lr * tRL_b
        new_rR = rR_b + tLR_b * rR * inv_lr * tRL_b
        rL, tRL, tLR, rR = new_rL, new_tRL, new_tLR, new_rR

    T = float(abs(tLR) ** 2)
    R = float(abs(rL) ** 2)
    unitarity_err = abs(T + R - 1.0)
    return T, R, unitarity_err, tLR, rL


def gamow_discrete(V: np.ndarray, E: float, dx: float) -> float:
    """Discrete WKB Gamow exponent sqrt(2) * dx * sum(sqrt(max(V - E, 0)))."""
    return float(math.sqrt(2.0) * dx * np.sum(np.sqrt(np.maximum(V - E, 0.0))))


def thomas_complex(a: np.ndarray, b: np.ndarray, c: np.ndarray, d: np.ndarray) -> np.ndarray:
    """Solve tridiagonal system a_i x_{i-1} + b_i x_i + c_i x_{i+1} = d_i in O(N)."""
    n = len(b)
    c_p = np.zeros(n, dtype=np.complex128)
    d_p = np.zeros(n, dtype=np.complex128)

    c_p[0] = c[0] / b[0]
    d_p[0] = d[0] / b[0]
    for i in range(1, n):
        denom = b[i] - a[i] * c_p[i - 1]
        if i < n - 1:
            c_p[i] = c[i] / denom
        d_p[i] = (d[i] - a[i] * d_p[i - 1]) / denom

    x = np.zeros(n, dtype=np.complex128)
    x[n - 1] = d_p[n - 1]
    for i in range(n - 2, -1, -1):
        x[i] = d_p[i] - c_p[i] * x[i + 1]
    return x


def crank_nicolson_step(psi: np.ndarray, V: np.ndarray, dx: float, dt: float) -> np.ndarray:
    """Single unitary Crank-Nicolson step for 1D TDSE with Dirichlet boundaries."""
    n = len(psi)
    t_hop = 1.0 / (2.0 * dx * dx)
    diag = 2.0 * t_hop + V

    # RHS = (I - i * dt/2 * H) psi
    alpha = 0.5j * dt
    rhs = (1.0 - alpha * diag) * psi
    rhs[:-1] += alpha * t_hop * psi[1:]
    rhs[1:] += alpha * t_hop * psi[:-1]

    # LHS = (I + i * dt/2 * H)
    a = np.full(n, -alpha * t_hop, dtype=np.complex128)
    a[0] = 0.0
    b = 1.0 + alpha * diag
    c = np.full(n, -alpha * t_hop, dtype=np.complex128)
    c[-1] = 0.0
    return thomas_complex(a, b, c, rhs)


def build_tridiag_hamiltonian(V: np.ndarray, t_hop: float) -> np.ndarray:
    """Build dense symmetric tridiagonal Hamiltonian H with main diagonal 2*t + V and off-diag -t."""
    n = len(V)
    H = np.diag(2.0 * t_hop + V)
    idx = np.arange(n - 1)
    H[idx, idx + 1] = -t_hop
    H[idx + 1, idx] = -t_hop
    return H
