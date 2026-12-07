"""Phase 3 Pillar 3: Floquet Coherent Destruction of Tunneling (CDT) & Photon-Assisted Tunneling (PAT)."""

import json
import math
import os
import numpy as np
from .core import crank_nicolson_step, build_tridiag_hamiltonian


def run_cdt_double_well():
    """Demonstrate Coherent Destruction of Tunneling at J0 zeros in a driven double well."""
    dx = 0.05
    x = np.arange(-5.0, 5.0 + 1e-9, dx)
    n = len(x)
    t_hop = 1.0 / (2.0 * dx * dx)

    d = 1.0
    Vb = 7.0
    V0 = Vb * ((x / d) ** 2 - 1.0) ** 2
    H = build_tridiag_hamiltonian(V0, t_hop)
    evals, evecs = np.linalg.eigh(H)

    # Ensure consistent relative sign so (psi0 + psi1)/sqrt(2) is localized on left (x < 0)
    psi0 = evecs[:, 0]
    psi1 = evecs[:, 1]
    if np.sum(psi0[x < 0] * psi1[x < 0]) < 0:
        psi1 = -psi1
    psi_L = (psi0 + psi1) / math.sqrt(2.0)
    psi_L /= math.sqrt(float(np.sum(np.abs(psi_L) ** 2) * dx))

    dE = float(evals[1] - evals[0])
    T_rabi = math.pi / dE
    omega = 1.8  # high-frequency Floquet regime: dE << omega << E2 - E1
    dt = 0.015
    t_total = min(T_rabi * 1.1, 20.0)
    n_steps = int(round(t_total / dt))

    # Dimensionless drive parameter u = 2 * F0 * d_eff / omega
    # Compute exact dipole matrix element d_eff = |<psi0 | x | psi1>|
    d_eff = float(abs(np.sum(psi0 * x * psi1)))
    u_grid = np.linspace(0.0, 6.2, 32)
    min_P_left = []
    mean_P_left = []
    max_norm_drift = 0.0
    sample_traces = {}
    t_axis = [round(s * dt, 4) for s in range(0, n_steps + 1, 10)]

    for u in u_grid:
        F0 = u * omega / (2.0 * d_eff)
        psi = psi_L.copy().astype(np.complex128)
        norm0 = float(np.sum(np.abs(psi) ** 2) * dx)
        p_left_list = []
        trace = []
        for s in range(n_steps + 1):
            p_l = float(np.sum(np.abs(psi[x < 0]) ** 2) * dx)
            p_left_list.append(p_l)
            if s % 10 == 0:
                trace.append(p_l)
            if s < n_steps:
                t_mid = (s + 0.5) * dt
                V_t = V0 + F0 * x * math.cos(omega * t_mid)
                psi = crank_nicolson_step(psi, V_t, dx, dt)
                norm = float(np.sum(np.abs(psi) ** 2) * dx)
                max_norm_drift = max(max_norm_drift, abs(norm - norm0))
        min_P_left.append(float(np.min(p_left_list)))
        mean_P_left.append(float(np.mean(p_left_list)))
        if abs(u - 0.0) < 0.05 or abs(u - 2.4) < 0.15 or abs(u - 3.8) < 0.15:
            sample_traces[f"u_{u:.2f}"] = trace

    return {
        "E0": float(evals[0]),
        "E1": float(evals[1]),
        "E2": float(evals[2]),
        "tunnel_splitting_dE": dE,
        "T_rabi": T_rabi,
        "omega": omega,
        "omega_over_dE": omega / dE,
        "E2_minus_E1_over_omega": float((evals[2] - evals[1]) / omega),
        "drive_form": "F0 * x * cos(omega * t)",
        "d_eff": d_eff,
        "u_grid": [round(float(u), 4) for u in u_grid],
        "min_P_left": min_P_left,
        "mean_P_left": mean_P_left,
        "t_axis": t_axis,
        "sample_traces": sample_traces,
        "max_norm_drift": max_norm_drift,
    }


def run_photon_assisted_tunneling():
    """Time-modulated barrier V(x,t) = V0(x)*(1 + alpha*cos(omega*t)) opening sidebands."""
    dx = 0.04
    dt = 0.015
    # Wide domain [-80, 80] prevents n=3 sideband (k3 = sqrt(14) ~ 3.74) wall reflections
    x = np.arange(-80.0, 80.0 + 1e-9, dx)
    V_static = np.where(np.abs(x) <= 1.0, 5.0, 0.0)
    E0 = 1.0
    k0 = math.sqrt(2.0 * E0)
    sigma = 2.5
    x0 = -12.0
    omega = 2.0
    n_steps = 1000

    psi_init = np.exp(-((x - x0) ** 2) / (2.0 * sigma ** 2)) * np.exp(1j * k0 * x)
    psi_init /= math.sqrt(float(np.sum(np.abs(psi_init) ** 2) * dx))
    norm0 = float(np.sum(np.abs(psi_init) ** 2) * dx)

    alphas = [0.0, 0.2, 0.4, 0.6, 0.8]
    results = []
    max_norm_drift = 0.0
    max_boundary_dens = 0.0
    sideband_k = None
    sideband_spec = {}

    for alpha in alphas:
        psi = psi_init.copy().astype(np.complex128)
        for s in range(n_steps):
            t_mid = (s + 0.5) * dt
            V_t = V_static * (1.0 + alpha * math.cos(omega * t_mid))
            psi = crank_nicolson_step(psi, V_t, dx, dt)
            norm = float(np.sum(np.abs(psi) ** 2) * dx)
            max_norm_drift = max(max_norm_drift, abs(norm - norm0))

        p_trans = float(np.sum(np.abs(psi[x > 1.0]) ** 2) * dx)
        bdens = float(max(abs(psi[0]) ** 2, abs(psi[-1]) ** 2))
        max_boundary_dens = max(max_boundary_dens, bdens)
        results.append({"alpha": alpha, "P_trans": p_trans, "boundary_density": bdens})

        if alpha in (0.0, 0.6):
            psi_r = np.where(x > 1.0, psi, 0.0)
            k_grid = np.fft.fftshift(np.fft.fftfreq(len(x), d=dx)) * 2.0 * math.pi
            fft_mag = np.abs(np.fft.fftshift(np.fft.fft(psi_r))) ** 2
            mask_k = (k_grid > 0.2) & (k_grid < 4.5)
            sideband_k = [round(float(kv), 4) for kv in k_grid[mask_k]]
            sideband_spec[f"alpha_{alpha:.1f}"] = (fft_mag[mask_k] / (np.max(fft_mag[mask_k]) + 1e-30)).tolist()

    return {
        "E0": E0,
        "omega": omega,
        "box": [-80.0, 80.0],
        "x0": x0,
        "results": results,
        "k_grid": sideband_k,
        "sideband_normalized": sideband_spec,
        "max_norm_drift": max_norm_drift,
        "max_boundary_density": max_boundary_dens,
    }


def run_pillar3(out_dir: str = "/root/qm_project/phase3_results"):
    os.makedirs(out_dir, exist_ok=True)
    cdt = run_cdt_double_well()
    pat = run_photon_assisted_tunneling()
    data = {"cdt": cdt, "pat": pat}
    out_path = os.path.join(out_dir, "pillar3_floquet_tdse.json")
    with open(out_path, "w") as f:
        json.dump(data, f, indent=2)
    print(f"[Pillar 3] Saved {out_path}")
    idx_cdt = int(np.argmax(cdt["min_P_left"]))
    print(f"  CDT peak freeze: u={cdt['u_grid'][idx_cdt]:.2f}, min_P_left={cdt['min_P_left'][idx_cdt]:.4f} (undriven min={cdt['min_P_left'][0]:.4f})")
    print(f"  PAT P_trans: alpha=0.0 -> {pat['results'][0]['P_trans']:.3e}, alpha=0.8 -> {pat['results'][-1]['P_trans']:.4f}")
    return data


if __name__ == "__main__":
    run_pillar3()
