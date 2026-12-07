"""Phase 3 Pillar 4: 2D Equal-Volume Barrier Tunneling (Strang-Cayley) & Peierls Aharonov-Bohm Interferometry."""

import json
import math
import os
import numpy as np


def thomas_batch(a: float, b: np.ndarray, c: float, d: np.ndarray) -> np.ndarray:
    """Vectorized Thomas solver along axis=0 for tridiagonal system with constant off-diagonals a, c."""
    n = b.shape[0]
    c_p = np.zeros_like(d, dtype=np.complex128)
    d_p = np.zeros_like(d, dtype=np.complex128)

    c_p[0] = c / b[0]
    d_p[0] = d[0] / b[0]
    for i in range(1, n):
        denom = b[i] - a * c_p[i - 1]
        if i < n - 1:
            c_p[i] = c / denom
        d_p[i] = (d[i] - a * d_p[i - 1]) / denom

    x = np.zeros_like(d, dtype=np.complex128)
    x[n - 1] = d_p[n - 1]
    for i in range(n - 2, -1, -1):
        x[i] = d_p[i] - c_p[i] * x[i + 1]
    return x


def cayley_x_step(psi: np.ndarray, Vx: np.ndarray, dx: float, dt_step: float) -> np.ndarray:
    """Unitary Cayley step along x (axis=0) for H_x + 0.5*V."""
    tx = 1.0 / (2.0 * dx * dx)
    diag = 2.0 * tx + Vx
    alpha = 0.5j * dt_step

    rhs = (1.0 - alpha * diag) * psi
    rhs[:-1, :] += alpha * tx * psi[1:, :]
    rhs[1:, :] += alpha * tx * psi[:-1, :]

    b = 1.0 + alpha * diag
    return thomas_batch(-alpha * tx, b, -alpha * tx, rhs)


def cayley_y_step(psi: np.ndarray, Vy: np.ndarray, dy: float, dt_step: float) -> np.ndarray:
    """Unitary Cayley step along y (axis=1) for H_y + 0.5*V."""
    ty = 1.0 / (2.0 * dy * dy)
    diag = 2.0 * ty + Vy
    alpha = 0.5j * dt_step

    rhs = (1.0 - alpha * diag) * psi
    rhs[:, :-1] += alpha * ty * psi[:, 1:]
    rhs[:, 1:] += alpha * ty * psi[:, :-1]

    b = 1.0 + alpha * diag
    return thomas_batch(-alpha * ty, b.T, -alpha * ty, rhs.T).T


def run_2d_equal_volume():
    """Compare 2D Slab, Converging Quantum Nozzle, and Double-Slit Cavity at identical 2D volume."""
    dx = dy = 0.10
    x = np.arange(-8.0, 8.0 + 1e-9, dx)
    y = np.arange(-4.0, 4.0 + 1e-9, dy)
    X, Y = np.meshgrid(x, y, indexing="ij")
    core = np.abs(X) <= 1.0
    target_vol = 64.0  # int V dx dy

    def norm_vol(V_raw):
        V_pos = np.where(core, np.maximum(V_raw, 0.0), 0.0)
        vol = float(np.sum(V_pos) * dx * dy)
        return V_pos * (target_vol / vol)

    # 1. Uniform 2D slab
    V_slab = norm_vol(np.ones_like(X))
    # 2. Converging quantum nozzle / soft channel at y = 0
    channel = 1.0 - 0.92 * np.exp(-(Y ** 2) / (2.0 * 0.55 ** 2))
    V_nozzle = norm_vol(channel * (1.0 + 0.4 * np.cos(math.pi * X / 2.0)))
    # 3. Double-slit aperture (two channels at y = +-1.1)
    slits = 1.0 - 0.90 * (
        np.exp(-((Y - 1.1) ** 2) / (2.0 * 0.35 ** 2))
        + np.exp(-((Y + 1.1) ** 2) / (2.0 * 0.35 ** 2))
    )
    V_slit = norm_vol(slits)

    E0 = 1.6
    kx = math.sqrt(2.0 * E0)
    psi0 = np.exp(-((X + 4.0) ** 2) / (2.0 * 0.9 ** 2) - (Y ** 2) / (2.0 * 1.5 ** 2)) * np.exp(1j * kx * X)
    psi0 = psi0.astype(np.complex128)
    psi0 /= math.sqrt(float(np.sum(np.abs(psi0) ** 2) * dx * dy))
    norm0 = float(np.sum(np.abs(psi0) ** 2) * dx * dy)

    dt = 0.025
    n_steps = 200  # t = 5.0
    iy0 = int(np.argmin(np.abs(y)))
    V_onaxis_thin = np.repeat(V_nozzle[:, iy0 : iy0 + 1], len(y), axis=1)
    geometries = {
        "slab_2d": V_slab,
        "nozzle_2d": V_nozzle,
        "double_slit_2d": V_slit,
        "onaxis_thin_control": V_onaxis_thin,
    }
    out = {
        "x": [round(float(v), 3) for v in x],
        "y": [round(float(v), 3) for v in y],
        "target_volume": target_vol,
        "E0": E0,
        "sigma_x": 0.9,
        "sigma_y": 1.5,
        "x0": -4.0,
        "results": {},
        "densities": {},
        "potentials": {},
    }

    for name, V in geometries.items():
        psi = psi0.copy()
        Vh = 0.5 * V
        max_drift = 0.0
        for _ in range(n_steps):
            psi = cayley_x_step(psi, Vh, dx, 0.5 * dt)
            psi = cayley_y_step(psi, Vh, dy, dt)
            psi = cayley_x_step(psi, Vh, dx, 0.5 * dt)
            cur_norm = float(np.sum(np.abs(psi) ** 2) * dx * dy)
            max_drift = max(max_drift, abs(cur_norm - norm0))

        p_trans = float(np.sum(np.abs(psi[X > 1.0]) ** 2) * dx * dy)
        p_refl = float(np.sum(np.abs(psi[X < -1.0]) ** 2) * dx * dy)
        p_core = float(np.sum(np.abs(psi[(X >= -1.0) & (X <= 1.0)]) ** 2) * dx * dy)
        out["results"][name] = {
            "P_trans": p_trans,
            "P_refl": p_refl,
            "P_core": p_core,
            "volume": float(np.sum(V) * dx * dy),
            "V_max": float(np.max(V)),
            "max_norm_drift": max_drift,
        }
        # Downsample density by 2x for compact JSON
        out["densities"][name] = (np.abs(psi[::2, ::2]) ** 2).tolist()
        out["potentials"][name] = V[::2, ::2].tolist()

    return out


def run_aharonov_bohm_peierls():
    """Exact Landauer transmission across a 2D tight-binding Aharonov-Bohm ring with Peierls phases."""
    # 24-site ring: site 0 (left lead), 1..11 (upper arm), 12 (right lead), 13..23 (lower arm)
    n_sites = 24
    t_hop = 1.0
    theta = 0.95  # inside band, asymmetric away from pi/2 to show rich interference
    E = 2.0 * t_hop - 2.0 * t_hop * math.cos(theta)
    sigma_lead = -t_hop * complex(math.cos(theta), math.sin(theta))
    gamma = 2.0 * t_hop * math.sin(theta)

    fluxes = np.linspace(0.0, 2.0, 101)
    T_ab = []
    max_hermitian_err = 0.0

    upper_edges = [(0, 1)] + [(k, k + 1) for k in range(1, 11)] + [(11, 12)]
    lower_edges = [(0, 13)] + [(k, k + 1) for k in range(13, 23)] + [(23, 12)]

    for phi_ratio in fluxes:
        H = np.zeros((n_sites, n_sites), dtype=np.complex128)
        # On-site 2*t_hop matching discrete Schrödinger convention
        np.fill_diagonal(H, 2.0 * t_hop)
        step_phase = 2.0 * math.pi * phi_ratio / len(upper_edges)
        peierls = np.exp(1j * step_phase)
        for u, v in upper_edges:
            H[u, v] = -t_hop * peierls
            H[v, u] = -t_hop * np.conj(peierls)
        for u, v in lower_edges:
            H[u, v] = -t_hop
            H[v, u] = -t_hop

        max_hermitian_err = max(max_hermitian_err, float(np.max(np.abs(H - H.conj().T))))
        Sigma = np.zeros((n_sites, n_sites), dtype=np.complex128)
        Sigma[0, 0] = sigma_lead
        Sigma[12, 12] = sigma_lead

        G = np.linalg.inv(E * np.eye(n_sites, dtype=np.complex128) - H - Sigma)
        T = float((gamma ** 2) * (abs(G[0, 12]) ** 2))
        T_ab.append(T)

    # Fragility controls at Phi/Phi_0 = 0.5: 1-site lead shift (11 vs 13) & 5% on-site disorder
    def eval_ab_point(right_site: int, disorder_w: float = 0.0, seed: int = 42) -> float:
        rng = np.random.default_rng(seed)
        up = [(k, (k + 1) % n_sites) for k in range(0, right_site)]
        lo = [(0, n_sites - 1)] + [(k, k - 1) for k in range(n_sites - 1, right_site, -1)]
        H_c = np.zeros((n_sites, n_sites), dtype=np.complex128)
        diag = 2.0 * t_hop + (rng.uniform(-disorder_w, disorder_w, size=n_sites) if disorder_w > 0 else 0.0)
        np.fill_diagonal(H_c, diag)
        p_step = np.exp(1j * 2.0 * math.pi * 0.5 / len(up))
        for u, v in up:
            H_c[u, v] = -t_hop * p_step
            H_c[v, u] = -t_hop * np.conj(p_step)
        for u, v in lo:
            H_c[u, v] = -t_hop
            H_c[v, u] = -t_hop
        S_c = np.zeros((n_sites, n_sites), dtype=np.complex128)
        S_c[0, 0] = sigma_lead
        S_c[right_site, right_site] = sigma_lead
        G_c = np.linalg.inv(E * np.eye(n_sites, dtype=np.complex128) - H_c - S_c)
        return float((gamma ** 2) * (abs(G_c[0, right_site]) ** 2))

    return {
        "n_sites": n_sites,
        "E": E,
        "theta": theta,
        "flux_ratio": [round(float(f), 4) for f in fluxes],
        "T_transmission": T_ab,
        "max_hermitian_err": max_hermitian_err,
        "T_min": float(np.min(T_ab)),
        "T_max": float(np.max(T_ab)),
        "periodicity_error": float(np.max(np.abs(np.array(T_ab[:50]) - np.array(T_ab[50:100])))),
        "T_asym_11_vs_13_at_half_flux": eval_ab_point(11, 0.0),
        "T_disorder_5pct_at_half_flux": eval_ab_point(12, 0.05),
    }


def run_pillar4(out_dir: str = "/root/qm_project/phase3_results"):
    os.makedirs(out_dir, exist_ok=True)
    sim2d = run_2d_equal_volume()
    ab = run_aharonov_bohm_peierls()
    data = {"sim2d": sim2d, "aharonov_bohm": ab}
    out_path = os.path.join(out_dir, "pillar4_2d_peierls.json")
    with open(out_path, "w") as f:
        json.dump(data, f, indent=2)
    print(f"[Pillar 4] Saved {out_path}")
    for k, r in sim2d["results"].items():
        print(f"  2D {k:14s}: P_trans={r['P_trans']:.4f}, norm_drift={r['max_norm_drift']:.2e}")
    print(f"  AB ring: T_min={ab['T_min']:.2e}, T_max={ab['T_max']:.4f}, period_err={ab['periodicity_error']:.2e}")
    return data


if __name__ == "__main__":
    run_pillar4()
