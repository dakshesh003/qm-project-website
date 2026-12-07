#!/usr/bin/env python3
"""
Phase 2 Extensive Quantum Mechanics Research Pipeline
=====================================================
Executes 5 deep computational studies and exports rational (Q) proof-carrying
witnesses for Lean 4 (`QuantumCert`) verification:
  1. Anomaly #9634 & Disordered Ensemble Spectroscopy (Breit-Wigner resonance,
     turning-point violation, exact discrete vs continuous Wronskian audit,
     and Crank-Nicolson wavepacket dwell-time trapping).
  2. Variational WKB Ceiling & Inverse Design at fixed area A=15.0
     (non-negative V>=0 vs signed V with attractive defect cavities).
  3. Exact PT-Symmetry Exceptional Point (eigenvalue + eigenvector coalescence)
     and Unidirectional Reflection Asymmetry (|T - 1| = sqrt(R_L * R_R)).
  4. Stark Effect & Field-Induced Quasi-Bound Escape Scaling.
  5. Export of exact rational (Q) witnesses for Lean 4 `quantum_cert`.
"""

import os
import json
import math
import time
from fractions import Fraction
import numpy as np

OUT_DIR = "/root/qm_project/phase2_results"
os.makedirs(OUT_DIR, exist_ok=True)


# ---------------------------------------------------------------------------
# Core Exact Discrete & Continuous Scattering Solvers
# ---------------------------------------------------------------------------
def scatter_continuous_k(E, x, V):
    """Exact backward recurrence with continuous k = sqrt(2E) boundary matching."""
    dx = x[1] - x[0]
    k = math.sqrt(2.0 * E)
    N = len(x)
    psi = np.zeros(N, dtype=complex)
    psi[-1] = np.exp(1j * k * x[-1])
    psi[-2] = np.exp(1j * k * x[-2])
    c = 2.0 * dx * dx
    for j in range(N - 2, 0, -1):
        psi[j - 1] = 2.0 * psi[j] - psi[j + 1] + c * (V[j] - E) * psi[j]
    denom = 2j * math.sin(k * dx)
    A = (psi[1] * np.exp(-1j * k * x[0]) - psi[0] * np.exp(-1j * k * x[1])) / denom
    B = (psi[0] * np.exp(1j * k * x[1]) - psi[1] * np.exp(1j * k * x[0])) / denom
    T = 1.0 / (abs(A) ** 2)
    R = (abs(B) / abs(A)) ** 2
    return T, R, A, B, psi


def scatter_discrete_dispersion(E, dx, V):
    """
    Exact lattice dispersion: 2 * dx^2 * E = 2 - 2 * cos(theta).
    Satisfies exact discrete Wronskian conservation |R|^2 + T = 1 to machine precision.
    """
    N = len(V)
    cos_theta = 1.0 - E * dx * dx
    if abs(cos_theta) >= 1.0:
        raise ValueError(f"E={E} outside discrete propagation band for dx={dx}")
    theta = math.acos(cos_theta)
    zeta = np.exp(1j * theta)
    psi = np.zeros(N, dtype=complex)
    psi[-1] = zeta ** (N - 1)
    psi[-2] = zeta ** (N - 2)
    c = 2.0 * dx * dx
    for j in range(N - 2, 0, -1):
        psi[j - 1] = 2.0 * psi[j] - psi[j + 1] + c * (V[j] - E) * psi[j]
    denom = 2j * math.sin(theta)
    A = (psi[1] - np.conj(zeta) * psi[0]) / denom
    B = (psi[0] * zeta - psi[1]) / denom
    T = 1.0 / (abs(A) ** 2)
    R = (abs(B) / abs(A)) ** 2
    W0 = (np.conj(psi[0]) * psi[1]).imag
    WN = (np.conj(psi[-2]) * psi[-1]).imag
    return T, R, A, B, psi, theta, abs(W0 - WN)


def scatter_left_and_right_complex(E, dx, V_complex):
    """
    Computes left-incident (T_L, R_L) and right-incident (T_R, R_R) scattering
    coefficients for a complex (e.g. PT-symmetric) potential under discrete dispersion.
    """
    N = len(V_complex)
    theta = math.acos(1.0 - E * dx * dx)
    zeta = np.exp(1j * theta)
    denom = 2j * math.sin(theta)
    c = 2.0 * dx * dx

    # Left incidence: backward from right outgoing wave zeta^j
    psiL = np.zeros(N, dtype=complex)
    psiL[-1] = zeta ** (N - 1)
    psiL[-2] = zeta ** (N - 2)
    for j in range(N - 2, 0, -1):
        psiL[j - 1] = 2.0 * psiL[j] - psiL[j + 1] + c * (V_complex[j] - E) * psiL[j]
    AL = (psiL[1] - np.conj(zeta) * psiL[0]) / denom
    BL = (psiL[0] * zeta - psiL[1]) / denom
    TL = 1.0 / (abs(AL) ** 2)
    RL = (abs(BL) / abs(AL)) ** 2

    # Right incidence: reverse the potential V_rev[j] = V[N-1-j]
    V_rev = V_complex[::-1]
    psiR = np.zeros(N, dtype=complex)
    psiR[-1] = zeta ** (N - 1)
    psiR[-2] = zeta ** (N - 2)
    for j in range(N - 2, 0, -1):
        psiR[j - 1] = 2.0 * psiR[j] - psiR[j + 1] + c * (V_rev[j] - E) * psiR[j]
    AR = (psiR[1] - np.conj(zeta) * psiR[0]) / denom
    BR = (psiR[0] * zeta - psiR[1]) / denom
    TR = 1.0 / (abs(AR) ** 2)
    RR = (abs(BR) / abs(AR)) ** 2
    return TL, RL, TR, RR


def gamow_discrete(V, E, dx):
    diff = np.maximum(V - E, 0.0)
    return math.sqrt(2.0) * dx * float(np.sum(np.sqrt(diff)))


# ---------------------------------------------------------------------------
# Pillar 1: Anomaly Spectroscopy, Wronskian Audit, & Dwell-Time Trapping
# ---------------------------------------------------------------------------
def study_anomalies():
    print("\n=== PILLAR 1: Anomaly Spectroscopy & TDSE Dwell Time ===")
    with open("/root/qm_project/anomalies_found.json") as f:
        data = json.load(f)
    x = np.array(data["metadata"]["x"])
    dx = float(data["metadata"]["dx"])
    E0 = float(data["metadata"]["E"])
    anomalies = sorted(data["anomalies"], key=lambda a: -a["transmission"])

    # Also regenerate a non-anomalous typical disordered barrier from the same distribution
    np.random.seed(42)
    N = len(x)
    W = 3.0
    V0 = 5.0
    mask = (x >= -W / 2) & (x <= W / 2)
    V_typ = np.zeros(N)
    V_typ[mask] = V0
    freqs = np.random.uniform(1, 10, size=5)
    amps = np.random.uniform(-V0, V0, size=5)
    for f_i, a_i in zip(freqs, amps):
        V_typ[mask] += a_i * np.sin(f_i * x[mask] + np.random.uniform(0, 2 * math.pi))
    for _ in range(np.random.randint(1, 8)):
        pos = np.random.uniform(-W / 2 + 0.2, W / 2 - 0.2)
        depth = np.random.uniform(-V0 - 3, V0 + 3)
        width = np.random.uniform(0.05, 0.2)
        V_typ += depth * np.exp(-((x - pos) ** 2) / (2 * width ** 2))
    V_typ[~mask] = 0.0

    # Equal-area rectangular baseline for Anomaly #9634
    area_best = anomalies[0]["area"]
    V_rect_eq = np.zeros(N)
    V_rect_eq[mask] = area_best / (np.sum(mask) * dx)

    Es = np.linspace(0.10, 2.50, 2401)
    records = []
    for a in anomalies:
        V = np.array(a["V_profile"])
        T_d, R_d, _, _, _, _, w_err = scatter_discrete_dispersion(E0, dx, V)
        T_c, R_c, _, _, _ = scatter_continuous_k(E0, x, V)
        gamma = gamow_discrete(V, E0, dx)
        T_wkb = math.exp(-2.0 * gamma)
        V_core = V[mask]
        frac_allowed = float(np.mean(V_core < E0))

        # High-res energy sweep around E in [0.1, 2.5]
        T_sweep = np.array([scatter_discrete_dispersion(e, dx, V)[0] for e in Es])
        peak_idx = int(np.argmax(T_sweep))
        E_peak = float(Es[peak_idx])
        T_peak = float(T_sweep[peak_idx])

        # FWHM around highest peak
        half = 0.5 * T_peak
        left = peak_idx
        while left > 0 and T_sweep[left] >= half:
            left -= 1
        right = peak_idx
        while right < len(Es) - 1 and T_sweep[right] >= half:
            right += 1
        fwhm = float(Es[right] - Es[left])
        Q_factor = E_peak / fwhm if fwhm > 0 else float("inf")

        rec = {
            "index": int(a["index"]),
            "area": float(a["area"]),
            "T_continuous_E1": float(T_c),
            "T_discrete_E1": float(T_d),
            "R_plus_T_discrete": float(R_d + T_d),
            "wronskian_drift": float(w_err),
            "cont_vs_disc_unitarity_err": float(abs((R_c + T_c) - 1.0)),
            "min_V": float(V_core.min()),
            "max_V": float(V_core.max()),
            "frac_below_E": frac_allowed,
            "gamma_wkb": float(gamma),
            "T_wkb_naive": float(T_wkb),
            "enhancement_over_wkb": float(T_d / max(T_wkb, 1e-300)),
            "E_peak": E_peak,
            "T_peak": T_peak,
            "fwhm": fwhm,
            "Q_factor": float(Q_factor),
        }
        records.append(rec)
        print(
            f"  Anomaly #{rec['index']}: Area={rec['area']:.2f}, T(E=1)={rec['T_discrete_E1']:.4f}, "
            f"E_peak={E_peak:.4f}, T_peak={T_peak:.4f}, FWHM={fwhm:.4f}, Q={Q_factor:.1f}, "
            f"|W0-WN|={w_err:.2e}, enhance/WKB={rec['enhancement_over_wkb']:.1e}x"
        )

    # Save full energy sweep for #9634, typical disorder, and equal-area rect
    V_best = np.array(anomalies[0]["V_profile"])
    T_best_sweep = [float(scatter_discrete_dispersion(e, dx, V_best)[0]) for e in Es]
    T_typ_sweep = [float(scatter_discrete_dispersion(e, dx, V_typ)[0]) for e in Es]
    T_rect_sweep = [float(scatter_discrete_dispersion(e, dx, V_rect_eq)[0]) for e in Es]

    # Crank-Nicolson Wavepacket Dwell Time Comparison on extended grid [-20, 20]
    L_wp = 20.0
    dx_wp = 0.04
    x_wp = np.arange(-L_wp, L_wp + 0.5 * dx_wp, dx_wp)
    N_wp = len(x_wp)

    def interp_potential(V_src):
        return np.interp(x_wp, x, V_src, left=0.0, right=0.0)

    def run_cn_dwell(V_pot, k0=math.sqrt(2.0 * 0.99), dt=0.02, steps=800):
        # Tridiagonal Crank-Nicolson using Thomas algorithm (numpy LU/solve)
        t_hop = 1.0 / (2.0 * dx_wp * dx_wp)
        H = np.diag(2.0 * t_hop + V_pot) + np.diag([-t_hop] * (N_wp - 1), 1) + np.diag([-t_hop] * (N_wp - 1), -1)
        A = np.eye(N_wp, dtype=complex) + 0.5j * dt * H
        B = np.eye(N_wp, dtype=complex) - 0.5j * dt * H
        A_inv_B = np.linalg.solve(A, B)

        sigma = 2.0
        x0 = -10.0
        psi = np.exp(-((x_wp - x0) ** 2) / (4.0 * sigma ** 2)) * np.exp(1j * k0 * x_wp)
        psi /= math.sqrt(float(np.sum(np.abs(psi) ** 2) * dx_wp))

        core_mask = (x_wp >= -1.5) & (x_wp <= 1.5)
        trans_mask = x_wp > 1.5
        refl_mask = x_wp < -1.5
        norms = []
        core_probs = []
        trans_probs = []
        refl_probs = []
        times = []
        for s in range(steps + 1):
            prob = np.abs(psi) ** 2
            norms.append(float(np.sum(prob) * dx_wp))
            core_probs.append(float(np.sum(prob[core_mask]) * dx_wp))
            trans_probs.append(float(np.sum(prob[trans_mask]) * dx_wp))
            refl_probs.append(float(np.sum(prob[refl_mask]) * dx_wp))
            times.append(round(s * dt, 4))
            if s < steps:
                psi = A_inv_B @ psi
        dwell_time = float(np.sum(core_probs) * dt)
        return {
            "times": times,
            "core_prob": core_probs,
            "trans_prob": trans_probs,
            "refl_prob": refl_probs,
            "norm_drift": float(max(abs(n - norms[0]) for n in norms)),
            "dwell_time": dwell_time,
            "peak_core_prob": float(max(core_probs)),
            "final_T": float(trans_probs[-1]),
        }

    wp_best = run_cn_dwell(interp_potential(V_best))
    wp_rect = run_cn_dwell(interp_potential(V_rect_eq))
    wp_typ = run_cn_dwell(interp_potential(V_typ))
    print(
        f"  Wavepacket CN Dwell Time: Anomaly #9634 = {wp_best['dwell_time']:.3f} (T_wp={wp_best['final_T']:.4f}, norm_drift={wp_best['norm_drift']:.2e})"
        f" vs Equal-Area Rect = {wp_rect['dwell_time']:.3f} (T_wp={wp_rect['final_T']:.4f})"
        f" vs Typical Disorder = {wp_typ['dwell_time']:.3f} (T_wp={wp_typ['final_T']:.4f})"
    )

    out = {
        "anomalies_summary": records,
        "energy_grid": [round(float(e), 4) for e in Es],
        "T_best_9634_sweep": T_best_sweep,
        "T_typical_sweep": T_typ_sweep,
        "T_rect_eq_sweep": T_rect_sweep,
        "V_best_9634": V_best.tolist(),
        "V_typical": V_typ.tolist(),
        "x_grid": x.tolist(),
        "wavepacket": {
            "times": wp_best["times"],
            "best_core": wp_best["core_prob"],
            "best_trans": wp_best["trans_prob"],
            "rect_core": wp_rect["core_prob"],
            "rect_trans": wp_rect["trans_prob"],
            "typ_core": wp_typ["core_prob"],
            "typ_trans": wp_typ["trans_prob"],
            "summary": {
                "best_dwell": wp_best["dwell_time"],
                "best_peak_core": wp_best["peak_core_prob"],
                "best_final_T": wp_best["final_T"],
                "best_norm_drift": wp_best["norm_drift"],
                "rect_dwell": wp_rect["dwell_time"],
                "rect_final_T": wp_rect["final_T"],
                "typ_dwell": wp_typ["dwell_time"],
                "typ_final_T": wp_typ["final_T"],
            },
        },
    }
    with open(os.path.join(OUT_DIR, "pillar1_anomalies.json"), "w") as f:
        json.dump(out, f)
    return out


# ---------------------------------------------------------------------------
# Pillar 2: Variational WKB Ceiling & Inverse-Designed Optimal Barriers
# ---------------------------------------------------------------------------
def study_inverse_design():
    print("\n=== PILLAR 2: Variational WKB Ceiling & Inverse Design (Fixed Area A=15.0) ===")
    N = 400
    L = 5.0
    x = np.linspace(-L, L, N)
    dx = float(x[1] - x[0])
    W = 3.0
    E = 1.0
    A_target = 15.0
    mask = (x >= -W / 2) & (x <= W / 2)
    idx_core = np.where(mask)[0]
    m_core = len(idx_core)
    Vbar = A_target / (m_core * dx)

    # Baseline uniform rectangular barrier
    V_rect = np.zeros(N)
    V_rect[idx_core] = Vbar
    T_rect, _, _, _, _, _, _ = scatter_discrete_dispersion(E, dx, V_rect)
    gamma_rect = gamow_discrete(V_rect, E, dx)

    # Basis of 16 cosine/sine Fourier modes + 6 localized Gaussians on [-W/2, W/2]
    rng = np.random.default_rng(2026)

    def eval_candidate(V_core_raw, nonneg=True):
        if nonneg:
            Vc = np.maximum(V_core_raw, 0.0)
            s = float(np.sum(Vc) * dx)
            if s <= 1e-9:
                Vc = np.full(m_core, Vbar)
            else:
                Vc = Vc * (A_target / s)
        else:
            # Keep total area strictly = A_target by additive shift or scaling positive+negative parts
            cur_area = float(np.sum(V_core_raw) * dx)
            Vc = V_core_raw + (A_target - cur_area) / (m_core * dx)
        V_full = np.zeros(N)
        V_full[idx_core] = Vc
        T, _, _, _, _, _, _ = scatter_discrete_dispersion(E, dx, V_full)
        gamma = gamow_discrete(V_full, E, dx)
        return T, gamma, V_full

    def optimize_barrier(nonneg, iters=500, n_basis=20):
        # Evolutionary Hill-Climbing + Cosine-Basis Search (fast, deterministic)
        xc = x[idx_core]
        best_T = T_rect
        best_V = V_rect.copy()
        best_gamma = gamma_rect
        coeffs = np.zeros(n_basis)
        history_T = []
        history_gamma = []

        def synth(c):
            val = np.full(m_core, Vbar)
            for k in range(n_basis // 2):
                freq = (k + 1) * math.pi / W
                val += c[2 * k] * np.cos(freq * xc) + c[2 * k + 1] * np.sin(freq * xc)
            return val

        # Random restarts + local refinement
        for it in range(iters):
            scale = 3.5 if it < 150 else (1.5 if it < 350 else 0.4)
            if it < 100:
                cand_c = rng.normal(0.0, scale, size=n_basis)
            else:
                cand_c = coeffs + rng.normal(0.0, scale, size=n_basis)
            T_c, g_c, V_c = eval_candidate(synth(cand_c), nonneg=nonneg)
            if T_c > best_T:
                best_T = T_c
                best_V = V_c
                best_gamma = g_c
                coeffs = cand_c
            if it % 10 == 0 or it == iters - 1:
                history_T.append(float(best_T))
                history_gamma.append(float(best_gamma))
        return best_T, best_gamma, best_V, history_T, history_gamma

    T_nonneg, g_nonneg, V_nonneg, histT_pos, histG_pos = optimize_barrier(nonneg=True, iters=600)
    T_signed, g_signed, V_signed, histT_sig, histG_sig = optimize_barrier(nonneg=False, iters=600)

    print(f"  Uniform Rect Baseline: Area={np.sum(V_rect)*dx:.4f}, gamma={gamma_rect:.4f} (Lean max!), T={T_rect:.4e}")
    print(
        f"  Inverse Design (V >= 0, Area={np.sum(V_nonneg)*dx:.4f}): "
        f"gamma={g_nonneg:.4f} <= {gamma_rect:.4f}, T={T_nonneg:.6f} ({T_nonneg/T_rect:.2e}x over rect)"
    )
    print(
        f"  Inverse Design (Signed V, Area={np.sum(V_signed)*dx:.4f}): "
        f"gamma={g_signed:.4f}, T={T_signed:.6f} ({T_signed/T_rect:.2e}x over rect)"
    )

    out = {
        "x": x.tolist(),
        "dx": dx,
        "A_target": A_target,
        "Vbar": float(Vbar),
        "rect": {"T": float(T_rect), "gamma": float(gamma_rect), "V": V_rect.tolist()},
        "nonneg_opt": {
            "T": float(T_nonneg),
            "gamma": float(g_nonneg),
            "V": V_nonneg.tolist(),
            "hist_T": histT_pos,
            "hist_gamma": histG_pos,
            "enhancement": float(T_nonneg / T_rect),
        },
        "signed_opt": {
            "T": float(T_signed),
            "gamma": float(g_signed),
            "V": V_signed.tolist(),
            "hist_T": histT_sig,
            "hist_gamma": histG_sig,
            "enhancement": float(T_signed / T_rect),
        },
    }
    with open(os.path.join(OUT_DIR, "pillar2_inverse_design.json"), "w") as f:
        json.dump(out, f)
    return out


# ---------------------------------------------------------------------------
# Pillar 3: Exact PT-Symmetry Exceptional Point & Unidirectional Reflection
# ---------------------------------------------------------------------------
def study_pt_symmetry():
    print("\n=== PILLAR 3: PT-Symmetry Exceptional Point & Unidirectional Reflection ===")
    N = 121  # odd N -> exact symmetric grid x[N-1-i] = -x[i]
    L = 1.0
    dx = 2.0 * L / (N + 1)
    x = np.array([-L + (i + 1) * dx for i in range(N)])
    t_hop = 1.0 / (2.0 * dx * dx)
    T_mat = (
        np.diag([2.0 * t_hop] * N)
        + np.diag([-t_hop] * (N - 1), 1)
        + np.diag([-t_hop] * (N - 1), -1)
    ).astype(complex)

    def pt_eig(gamma):
        V = np.array([-1j * gamma if xi < -1e-12 else (1j * gamma if xi > 1e-12 else 0j) for xi in x])
        H = T_mat + np.diag(V)
        evals, evecs = np.linalg.eig(H)
        idx = np.argsort(evals.real)
        evals = evals[idx]
        evecs = evecs[:, idx]
        overlap01 = abs(np.vdot(evecs[:, 0], evecs[:, 1]))
        return evals[:4], overlap01

    gammas = np.linspace(0.0, 5.0, 201)
    e0_re, e0_im, e1_re, e1_im, ov01 = [], [], [], [], []
    for g in gammas:
        ev, ov = pt_eig(float(g))
        e0_re.append(float(ev[0].real))
        e0_im.append(float(ev[0].imag))
        e1_re.append(float(ev[1].real))
        e1_im.append(float(ev[1].imag))
        ov01.append(float(ov))

    # Locate exact Exceptional Point via binary search on max(|Im E0|, |Im E1|) > 1e-7
    lo, hi = 0.0, 5.0
    for _ in range(50):
        mid = 0.5 * (lo + hi)
        ev, _ = pt_eig(mid)
        if max(abs(ev[0].imag), abs(ev[1].imag)) > 1e-7:
            hi = mid
        else:
            lo = mid
    gamma_ep = 0.5 * (lo + hi)
    ev_ep, ov_ep = pt_eig(gamma_ep)
    print(f"  Exact Exceptional Point: gamma_EP = {gamma_ep:.6f} (|Im E0| transitions from 0; overlap|<psi0|psi1>|={ov_ep:.4f})")

    # Unidirectional reflection asymmetry in PT-symmetric periodic Bragg grating:
    # V(x) = V1 * cos(2 k_B x) + i * V2 * sin(2 k_B x) inside [-W/2, W/2]
    N_sc = 501
    L_sc = 5.0
    dx_sc = 2.0 * L_sc / (N_sc - 1)
    x_sc = np.linspace(-L_sc, L_sc, N_sc)
    E_sc = 1.0
    k_B = math.sqrt(2.0 * E_sc)
    W_sc = 4.0 * math.pi / k_B  # integer Bragg periods
    core = np.abs(x_sc) <= W_sc / 2.0
    V1 = 0.35
    V2_vals = np.linspace(0.0, 0.70, 141)
    TLs, RLs, RRs, pseudounit_err = [], [], [], []
    for v2 in V2_vals:
        Vc = np.zeros(N_sc, dtype=complex)
        Vc[core] = V1 * np.cos(2.0 * k_B * x_sc[core]) + 1j * v2 * np.sin(2.0 * k_B * x_sc[core])
        TL, RL, TR, RR = scatter_left_and_right_complex(E_sc, dx_sc, Vc)
        TLs.append(float(TL))
        RLs.append(float(RL))
        RRs.append(float(RR))
        # Generalized PT conservation law: |T - 1| = sqrt(R_L * R_R)
        pseudounit_err.append(abs(abs(TL - 1.0) - math.sqrt(RL * RR)))

    best_idx = int(np.argmin(RLs))
    print(
        f"  Unidirectional Invisibility at V2={V2_vals[best_idx]:.4f} (V1={V1}): "
        f"T={TLs[best_idx]:.6f}, R_L={RLs[best_idx]:.6e}, R_R={RRs[best_idx]:.4f}, "
        f"max ||T-1|-sqrt(RL*RR)|={max(pseudounit_err):.2e}"
    )

    out = {
        "gammas": gammas.tolist(),
        "e0_real": e0_re,
        "e0_imag": e0_im,
        "e1_real": e1_re,
        "e1_imag": e1_im,
        "overlap01": ov01,
        "gamma_ep": float(gamma_ep),
        "overlap_at_ep": float(ov_ep),
        "V1": V1,
        "V2_vals": V2_vals.tolist(),
        "T_pt_scatter": TLs,
        "R_L": RLs,
        "R_R": RRs,
        "max_pseudounitarity_err": float(max(pseudounit_err)),
        "unidir_point": {
            "V2": float(V2_vals[best_idx]),
            "T": float(TLs[best_idx]),
            "R_L": float(RLs[best_idx]),
            "R_R": float(RRs[best_idx]),
        },
    }
    with open(os.path.join(OUT_DIR, "pillar3_pt_symmetry.json"), "w") as f:
        json.dump(out, f)
    return out


# ---------------------------------------------------------------------------
# Pillar 4: Stark Shift & Field-Induced Tunneling Crossover
# ---------------------------------------------------------------------------
def study_stark_effect():
    print("\n=== PILLAR 4: Stark Shift & Field-Induced Tunneling Crossover ===")
    N = 400
    x = np.linspace(-8.0, 8.0, N)
    dx = float(x[1] - x[0])
    t_hop = 1.0 / (2.0 * dx * dx)
    T_mat = np.diag([2.0 * t_hop] * N) + np.diag([-t_hop] * (N - 1), 1) + np.diag([-t_hop] * (N - 1), -1)

    V_well = np.where(np.abs(x) <= 1.5, 0.0, 12.0)
    fields = np.linspace(0.0, 2.5, 26)
    E0_vals, E1_vals, dip_moments, tunnel_tail = [], [], [], []
    for F in fields:
        V = V_well - F * x
        H = T_mat + np.diag(V)
        evals, evecs = np.linalg.eigh(H)
        psi0 = evecs[:, 0]
        psi0 /= math.sqrt(float(np.sum(psi0 ** 2) * dx))
        E0_vals.append(float(evals[0]))
        E1_vals.append(float(evals[1]))
        dip_moments.append(float(np.sum(x * (psi0 ** 2)) * dx))
        # Probability leaked past x > 1.5 (field-lowering side)
        tunnel_tail.append(float(np.sum((psi0[x > 1.5]) ** 2) * dx))

    E0_base = E0_vals[0]
    shifts = [e - E0_base for e in E0_vals]
    # Fit quadratic Stark polarizability on small F (0..0.6)
    small = fields <= 0.6
    alpha_fit = -2.0 * np.polyfit(fields[small] ** 2, np.array(shifts)[small], 1)[0]
    print(
        f"  Zero-field E0={E0_base:.5f}; at F=2.5: shift={shifts[-1]:.4f}, "
        f"<x>={dip_moments[-1]:.4f}, tail(x>1.5)={tunnel_tail[-1]:.4f}, polarizability alpha~{alpha_fit:.4f}"
    )

    out = {
        "fields": fields.tolist(),
        "E0": E0_vals,
        "E1": E1_vals,
        "stark_shift": shifts,
        "dipole_x": dip_moments,
        "tunnel_tail_prob": tunnel_tail,
        "polarizability_alpha": float(alpha_fit),
    }
    with open(os.path.join(OUT_DIR, "pillar4_stark.json"), "w") as f:
        json.dump(out, f)
    return out


# ---------------------------------------------------------------------------
# Pillar 5: Export Exact Rational (Q) Certificates for Lean 4 CertVerifier
# ---------------------------------------------------------------------------
def export_lean_certificates():
    print("\n=== PILLAR 5: Exporting Exact Rational (Q) Witnesses for Lean 4 ===")
    # 1. Exact Spectral Witness (N=12 Infinite Well / Harmonic Oscillator ground state from solve_schrodinger logic)
    import sys
    sys.path.insert(0, "/root/qm_project")
    from verify_pure_python import solve_schrodinger, linspace

    # Infinite square well N=12 (compact exact rational verification in Lean)
    N_spec = 12
    L_spec = 1.0
    x_isw = linspace(0.0, L_spec, N_spec + 2)[1:-1]
    dx_isw = L_spec / (N_spec + 1)
    V_isw = [0.0] * N_spec
    eigs_isw, wfs_isw, _ = solve_schrodinger(x_isw, V_isw, num_states=2)

    # Harmonic oscillator N=16
    N_ho = 16
    x_ho = linspace(-4.0, 4.0, N_ho)
    V_ho = [0.5 * xi * xi for xi in x_ho]
    eigs_ho, wfs_ho, _ = solve_schrodinger(x_ho, V_ho, num_states=2)

    # Disordered Anomaly core (downsampled N=16 discrete scattering witness with exact Q[i] phasor!)
    # Use theta = pi/3? No, cos(pi/3) = 1/2, sin(pi/3) = sqrt(3)/2 (irrational).
    # Use exact Pythagorean unit-circle rational phasor: zeta = 3/5 + 4/5 i!
    # Then cos(theta) = 3/5, sin(theta) = 4/5, and 2 dx^2 E = 2 - 2*(3/5) = 4/5!
    # Taking dx = 1/2 gives E = (4/5) / (2 * 1/4) = 8/5 = 1.6 (EXACT RATIONALS!)
    dx_q = Fraction(1, 2)
    E_q = Fraction(8, 5)
    # 12-point barrier inspired by Anomaly #9634 (alternating positive wall + attractive dip)
    V_q = [
        Fraction(0), Fraction(0),
        Fraction(5), Fraction(-3), Fraction(6), Fraction(-4),
        Fraction(5), Fraction(-3), Fraction(4), Fraction(0),
        Fraction(0), Fraction(0),
    ]
    N_sc = len(V_q)
    # Exact backward recurrence in Q[i]!
    zeta_re, zeta_im = Fraction(3, 5), Fraction(4, 5)

    def cmul(a, b):
        return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])

    def cpow(z, k):
        res = (Fraction(1), Fraction(0))
        for _ in range(k):
            res = cmul(res, z)
        return res

    psi_q = [(Fraction(0), Fraction(0))] * N_sc
    psi_q[-1] = cpow((zeta_re, zeta_im), N_sc - 1)
    psi_q[-2] = cpow((zeta_re, zeta_im), N_sc - 2)
    c_q = 2 * dx_q * dx_q
    for j in range(N_sc - 2, 0, -1):
        coef = 2 + c_q * (V_q[j] - E_q)
        psi_q[j - 1] = (
            coef * psi_q[j][0] - psi_q[j + 1][0],
            coef * psi_q[j][1] - psi_q[j + 1][1],
        )

    # Extract exact A, B in Q[i] with denom = 2i * (4/5) = (8/5) i
    # num_A = psi_1 - conj(zeta) * psi_0; A = num_A / (i * 8/5) => (-i * 5/8) * num_A
    z_conj = (zeta_re, -zeta_im)
    p0_conj = cmul(z_conj, psi_q[0])
    numA = (psi_q[1][0] - p0_conj[0], psi_q[1][1] - p0_conj[1])
    A_q = (Fraction(5, 8) * numA[1], -Fraction(5, 8) * numA[0])

    p0_z = cmul((zeta_re, zeta_im), psi_q[0])
    numB = (p0_z[0] - psi_q[1][0], p0_z[1] - psi_q[1][1])
    B_q = (Fraction(5, 8) * numB[1], -Fraction(5, 8) * numB[0])

    absA2 = A_q[0] ** 2 + A_q[1] ** 2
    absB2 = B_q[0] ** 2 + B_q[1] ** 2
    assert absA2 - absB2 == 1, f"Exact Q[i] unitarity check failed: {absA2 - absB2}"
    T_exact_q = Fraction(1, 1) / absA2
    print(f"  Exact Q[i] Scattering Witness (N={N_sc}): |A|^2 - |B|^2 = {absA2 - absB2}, T = {float(T_exact_q):.6f}")

    def to_rat_list(vals, denom_limit=1000000):
        return [[Fraction(v).limit_denominator(denom_limit).numerator,
                 Fraction(v).limit_denominator(denom_limit).denominator] for v in vals]

    def frac_pair(f):
        return [f.numerator, f.denominator]

    # Compute exact residual in Q for spectral witnesses
    def spectral_witness(name, V_list, dx_val, E_val, psi_list):
        N_w = len(V_list)
        dx_f = Fraction(dx_val).limit_denominator(10**6)
        t_f = Fraction(1, 1) / (2 * dx_f * dx_f)
        V_f = [Fraction(v).limit_denominator(10**6) for v in V_list]
        mu_f = Fraction(E_val).limit_denominator(10**8)
        psi_f = [Fraction(p).limit_denominator(10**8) for p in psi_list]
        norm_sq = sum(p * p for p in psi_f)
        res_sq = Fraction(0)
        for i in range(N_w):
            Hp = (2 * t_f + V_f[i]) * psi_f[i]
            if i > 0:
                Hp -= t_f * psi_f[i - 1]
            if i + 1 < N_w:
                Hp -= t_f * psi_f[i + 1]
            r = Hp - mu_f * psi_f[i]
            res_sq += r * r
        eps = Fraction(math.sqrt(float(res_sq / norm_sq)) * 1.05 + 1e-7).limit_denominator(10**8)
        print(f"  Spectral Witness '{name}' (N={N_w}): mu={float(mu_f):.6f}, eps={float(eps):.3e}")
        return {
            "name": name,
            "N": N_w,
            "t": frac_pair(t_f),
            "V": [frac_pair(v) for v in V_f],
            "mu": frac_pair(mu_f),
            "psi": [frac_pair(p) for p in psi_f],
            "eps": frac_pair(eps),
        }

    spec_isw = spectral_witness("infinite_well_n1", V_isw, dx_isw, eigs_isw[0], wfs_isw[0])
    spec_ho = spectral_witness("harmonic_oscillator_n0", V_ho, x_ho[1] - x_ho[0], eigs_ho[0], wfs_ho[0])

    # Export rational WKB barrier check (Area=15.0, m=12, Vbar=5 >= 2E=2)
    wkb_witness = {
        "E": [1, 1],
        "dx": [1, 4],
        "Vbar": [5, 1],
        "V": [[5, 1], [3, 1], [7, 1], [5, 1], [1, 1], [9, 1], [8, 1], [2, 1], [6, 1], [4, 1], [5, 1], [5, 1]],
    }

    certs = {
        "spectral_witnesses": [spec_isw, spec_ho],
        "scattering_exact_qi": {
            "N": N_sc,
            "dx": frac_pair(dx_q),
            "E": frac_pair(E_q),
            "cos_theta": frac_pair(zeta_re),
            "sin_theta": frac_pair(zeta_im),
            "V": [frac_pair(v) for v in V_q],
            "psi_re": [frac_pair(p[0]) for p in psi_q],
            "psi_im": [frac_pair(p[1]) for p in psi_q],
            "A_re": frac_pair(A_q[0]),
            "A_im": frac_pair(A_q[1]),
            "B_re": frac_pair(B_q[0]),
            "B_im": frac_pair(B_q[1]),
            "T_exact": frac_pair(T_exact_q),
        },
        "wkb_witness": wkb_witness,
    }
    with open(os.path.join(OUT_DIR, "lean_certificates.json"), "w") as f:
        json.dump(certs, f, indent=2)
    return certs


if __name__ == "__main__":
    t0 = time.time()
    study_anomalies()
    study_inverse_design()
    study_pt_symmetry()
    study_stark_effect()
    export_lean_certificates()
    print(f"\n[+] Phase 2 extensive research completed in {time.time() - t0:.2f}s.")
