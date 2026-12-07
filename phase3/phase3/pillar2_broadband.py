"""Phase 3 Pillar 2: Broadband Quantum Bandpass Inverse Design & TDSE Wave Packet Verification."""

import json
import math
import os
import numpy as np
from .core import scatter_discrete_dispersion, gamow_discrete, crank_nicolson_step


def build_nonneg_area_barrier(coeffs: np.ndarray, u_core: np.ndarray, target_area: float, dx: float) -> np.ndarray:
    """Construct strictly non-negative symmetric cosine-Fourier barrier with exact discrete area."""
    m = len(u_core)
    vbar = target_area / (m * dx)
    raw = np.full(m, vbar, dtype=np.float64)
    for k, c in enumerate(coeffs, start=1):
        raw += c * np.cos(k * math.pi * u_core)
    raw = np.maximum(raw, 0.0)
    cur_area = float(np.sum(raw) * dx)
    if cur_area < 1e-12:
        return np.full(m, vbar, dtype=np.float64)
    return raw * (target_area / cur_area)


def evolve_barrier(
    n_modes: int,
    energies: np.ndarray,
    objective: str,
    iters: int = 800,
    seed: int = 2026,
    target_area: float = 15.0,
):
    """Multi-start + log-curriculum evolutionary search for non-negative equal-area barriers."""
    dx = 0.02
    # Cell-centered symmetric grid: |x| < 1.5 contains exactly 150 cells => W = 150 * 0.02 = 3.00 exact
    x = (np.arange(300) - 149.5) * dx
    core_mask = np.abs(x) < 1.5
    # Symmetric coordinate in [-1, 1] so cos(k*pi*xc) is strictly even
    xc = x[core_mask] / 1.5
    rng = np.random.default_rng(seed)

    def eval_core(Vc):
        V_full = np.zeros_like(x)
        V_full[core_mask] = Vc
        Ts = [scatter_discrete_dispersion(float(E), dx, V_full)[0] for E in energies]
        t_arr = np.array(Ts, dtype=np.float64)
        # Smooth log-transmission term guides optimizer out of flat T~0 plateau, plus linear passband floor
        log_score = float(np.mean(np.log10(t_arr + 1e-12)))
        if objective == "mean":
            score = float(np.mean(t_arr)) + 0.05 * log_score
        elif objective == "minmax":
            score = float(np.min(t_arr) + 0.35 * np.mean(t_arr)) + 0.04 * log_score
        else:
            score = float(t_arr[0]) + 0.02 * log_score
        return score, Ts

    best_coeffs = np.zeros(n_modes, dtype=np.float64)
    best_score, best_Ts = eval_core(build_nonneg_area_barrier(best_coeffs, xc, target_area, dx))

    # Phase A: broad random exploration (first 250 trials) to find deep Bragg troughs
    for _ in range(250):
        c = rng.normal(0.0, 4.5, size=n_modes)
        Vc = build_nonneg_area_barrier(c, xc, target_area, dx)
        s, Ts = eval_core(Vc)
        if s > best_score:
            best_score, best_coeffs, best_Ts = s, c, Ts

    # Phase B: (1+8) annealed local refinement
    for step in range(iters):
        sigma = 2.2 if step < int(0.35 * iters) else (0.9 if step < int(0.75 * iters) else 0.25)
        cand_best_s = -1e9
        cand_best_c = None
        cand_best_Ts = None
        for _ in range(8):
            c = best_coeffs + rng.normal(0.0, sigma, size=n_modes)
            Vc = build_nonneg_area_barrier(c, xc, target_area, dx)
            s, Ts = eval_core(Vc)
            if s > cand_best_s:
                cand_best_s, cand_best_c, cand_best_Ts = s, c, Ts
        if cand_best_s > best_score:
            best_score, best_coeffs, best_Ts = cand_best_s, cand_best_c, cand_best_Ts

    V_opt_core = build_nonneg_area_barrier(best_coeffs, xc, target_area, dx)
    V_opt_full = np.zeros_like(x)
    V_opt_full[core_mask] = V_opt_core
    return x, core_mask, V_opt_full, best_coeffs, best_Ts


def exact_wavepacket_k_integral(V_prof: np.ndarray, dx_prof: float, sigma_wp: float, E0: float = 1.0) -> float:
    """Analytical momentum-space integral int |psi_tilde(k)|^2 T(E(k)) dk for Gaussian packet."""
    k0 = math.sqrt(2.0 * E0)
    k_grid = np.linspace(max(0.05, k0 - 6.0 / sigma_wp), k0 + 6.0 / sigma_wp, 320)
    dk = float(k_grid[1] - k_grid[0])
    weights = (sigma_wp / math.sqrt(math.pi)) * np.exp(-(sigma_wp ** 2) * ((k_grid - k0) ** 2))
    weights /= float(np.sum(weights) * dk)
    T_vals = np.array([scatter_discrete_dispersion(0.5 * float(k) ** 2, dx_prof, V_prof)[0] for k in k_grid])
    return float(np.sum(weights * T_vals) * dk)


def tdse_wavepacket_transmission(
    V_core_x: np.ndarray,
    V_core: np.ndarray,
    sigma_wp: float,
    E0: float = 1.0,
    dx: float = 0.04,
):
    """Verify real dynamical transmission of a Gaussian wave packet via Crank-Nicolson TDSE.

    Uses wide domain [-70, 70] and launch x0 = -24.0 so initial tail overlap past the barrier
    and boundary wall reflections are both < 10^{-13}.
    """
    dt = 0.02
    x = np.arange(-70.0, 70.0 + 1e-9, dx)
    V = np.interp(x, V_core_x, V_core, left=0.0, right=0.0)

    k0 = math.sqrt(2.0 * E0)
    x0 = -24.0
    psi = np.exp(-((x - x0) ** 2) / (2.0 * sigma_wp ** 2)) * np.exp(1j * k0 * x)
    psi /= math.sqrt(float(np.sum(np.abs(psi) ** 2) * dx))
    norm0 = float(np.sum(np.abs(psi) ** 2) * dx)
    p_init_right = float(np.sum(np.abs(psi[x > -1.5]) ** 2) * dx)

    # Propagate t = 30.0 (k0 = 1.414 moves +42.4 from x0=-24 -> +18.4, cleanly past barrier x=1.5)
    n_steps = 1500
    max_norm_drift = 0.0
    for _ in range(n_steps):
        psi = crank_nicolson_step(psi, V, dx, dt)
        norm = float(np.sum(np.abs(psi) ** 2) * dx)
        max_norm_drift = max(max_norm_drift, abs(norm - norm0))

    p_trans = float(np.sum(np.abs(psi[x > 1.5]) ** 2) * dx)
    p_refl = float(np.sum(np.abs(psi[x < -1.5]) ** 2) * dx)
    p_core = float(np.sum(np.abs(psi[(x >= -1.5) & (x <= 1.5)]) ** 2) * dx)
    boundary_dens = float(max(abs(psi[0]) ** 2, abs(psi[-1]) ** 2))
    return {
        "P_trans": p_trans,
        "P_refl": p_refl,
        "P_core": p_core,
        "P_init_right": p_init_right,
        "boundary_density": boundary_dens,
        "max_norm_drift": max_norm_drift,
    }


def run_pillar2(out_dir: str = "/root/qm_project/phase3_results"):
    os.makedirs(out_dir, exist_ok=True)
    dx = 0.02
    # Cell-centered grid: |x| < 1.5 has exactly 150 cells => W = 3.00 exact (no fencepost error)
    x = (np.arange(300) - 149.5) * dx
    core_mask = np.abs(x) < 1.5
    m_core = int(np.sum(core_mask))
    target_area = 15.0

    # Baseline uniform rectangle (exact V = 5.0, W = 3.00)
    V_rect = np.zeros_like(x)
    V_rect[core_mask] = target_area / (m_core * dx)

    # Energy grids
    E_band = np.linspace(0.85, 1.15, 13)
    E_scan = np.linspace(0.30, 1.80, 151)

    # Optimize 3 regimes
    _, _, V_mono, _, _ = evolve_barrier(16, np.array([1.0]), "mono", iters=450, seed=101, target_area=target_area)
    _, _, V_broad16, _, _ = evolve_barrier(16, E_band, "minmax", iters=550, seed=202, target_area=target_area)
    _, _, V_smooth4, _, _ = evolve_barrier(4, E_band, "minmax", iters=450, seed=303, target_area=target_area)

    barriers = {
        "rect": V_rect,
        "mono_16": V_mono,
        "broadband_16": V_broad16,
        "smooth_4": V_smooth4,
    }

    spectra = {}
    band_stats = {}
    tdse_checks = {}

    for name, V in barriers.items():
        T_scan = [scatter_discrete_dispersion(float(E), dx, V)[0] for E in E_scan]
        T_band = [scatter_discrete_dispersion(float(E), dx, V)[0] for E in E_band]
        gam_1 = gamow_discrete(V[core_mask], 1.0, dx)
        gam_085 = gamow_discrete(V[core_mask], 0.85, dx)
        gam_rect_1 = gamow_discrete(V_rect[core_mask], 1.0, dx)
        gam_rect_085 = gamow_discrete(V_rect[core_mask], 0.85, dx)

        spectra[name] = T_scan
        band_stats[name] = {
            "T_at_1": float(scatter_discrete_dispersion(1.0, dx, V)[0]),
            "T_band_mean": float(np.mean(T_band)),
            "T_band_min": float(np.min(T_band)),
            "T_band_max": float(np.max(T_band)),
            "gamow_E1": gam_1,
            "gamow_E085": gam_085,
            "gamow_rect_E1": gam_rect_1,
            "gamow_rect_E085": gam_rect_085,
            "area": float(np.sum(V) * dx),
            "width": float(m_core * dx),
            "V_min_core": float(np.min(V[core_mask])),
            "V_max_core": float(np.max(V[core_mask])),
        }
        tdse_s4 = tdse_wavepacket_transmission(x, V, sigma_wp=4.0, E0=1.0)
        tdse_s15 = tdse_wavepacket_transmission(x, V, sigma_wp=1.5, E0=1.0)
        tdse_s4["exact_k_integral"] = exact_wavepacket_k_integral(V, dx, sigma_wp=4.0, E0=1.0)
        tdse_s15["exact_k_integral"] = exact_wavepacket_k_integral(V, dx, sigma_wp=1.5, E0=1.0)
        tdse_checks[name] = {
            "narrow_wp_sigma4": tdse_s4,
            "broad_wp_sigma1p5": tdse_s15,
        }

    # Convergence check on broadband_16 spike at dx=0.02 vs dx=0.04 in steady state
    V_b16_dx04 = np.interp((np.arange(150) - 74.5) * 0.04, x, V_broad16, left=0.0, right=0.0)
    convergence_check = {
        "T_broad16_E1_dx02": float(scatter_discrete_dispersion(1.0, 0.02, V_broad16)[0]),
        "T_broad16_E1_dx04": float(scatter_discrete_dispersion(1.0, 0.04, V_b16_dx04)[0]),
        "T_delta_limit_E085": 1.0 / (1.0 + (target_area ** 2) / (2.0 * 0.85)),
        "T_delta_limit_E1": 1.0 / (1.0 + (target_area ** 2) / (2.0 * 1.0)),
    }

    data = {
        "x": x.tolist(),
        "E_scan": [round(float(e), 4) for e in E_scan],
        "E_band": [round(float(e), 4) for e in E_band],
        "profiles": {k: v.tolist() for k, v in barriers.items()},
        "spectra": spectra,
        "band_stats": band_stats,
        "tdse_checks": tdse_checks,
        "convergence_check": convergence_check,
    }
    out_path = os.path.join(out_dir, "pillar2_broadband.json")
    with open(out_path, "w") as f:
        json.dump(data, f, indent=2)
    print(f"[Pillar 2] Saved {out_path}")
    for k, st in band_stats.items():
        wp_b = tdse_checks[k]["broad_wp_sigma1p5"]["P_trans"]
        wp_n = tdse_checks[k]["narrow_wp_sigma4"]["P_trans"]
        ex_b = tdse_checks[k]["broad_wp_sigma1p5"]["exact_k_integral"]
        ex_n = tdse_checks[k]["narrow_wp_sigma4"]["exact_k_integral"]
        print(
            f"  {k:13s} | gam(0.85)={st['gamow_E085']:.4f} | min={st['T_band_min']:.3e} | "
            f"TDSE(1.5)={wp_b:.3e} (exact {ex_b:.3e}) | TDSE(4.0)={wp_n:.3e} (exact {ex_n:.3e})"
        )
    return data


if __name__ == "__main__":
    run_pillar2()
