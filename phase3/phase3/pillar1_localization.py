"""Phase 3 Pillar 1: Aubry-Andre-Harper Duality, Random-Dimer Delocalization, and Fibonacci Quasicrystals."""

import json
import math
import os
import numpy as np
from .core import scatter_discrete_dispersion, scatter_s_matrix_redheffer, build_tridiag_hamiltonian


def ipr(psi: np.ndarray) -> float:
    """Inverse participation ratio sum(|psi|^4) / (sum(|psi|^2))^2."""
    p2 = np.abs(psi) ** 2
    s = np.sum(p2)
    return float(np.sum(p2 ** 2) / (s * s))


def run_aah_transition(N: int = 233):
    """Sweep Aubry-Andre-Harper modulation lambda/t across critical point lambda_c = 2t."""
    beta = (math.sqrt(5.0) - 1.0) / 2.0
    t_hop = 1.0
    dx = 1.0 / math.sqrt(2.0)  # 2*dx^2 = 1 => t_hop = 1.0
    j = np.arange(N, dtype=np.float64)
    phi = 0.37

    lambdas = np.linspace(0.2, 4.0, 39)
    mean_ipr = []
    min_ipr = []
    max_ipr = []
    trans_band_center = []
    lyapunov_band_center = []

    for lam in lambdas:
        V = lam * np.cos(2.0 * math.pi * beta * j + phi)
        H = build_tridiag_hamiltonian(V, t_hop)
        evals, evecs = np.linalg.eigh(H)
        iprs = np.array([ipr(evecs[:, k]) for k in range(N)])
        mean_ipr.append(float(np.mean(iprs)))
        min_ipr.append(float(np.min(iprs)))
        max_ipr.append(float(np.max(iprs)))

        # Scattering at band center E = 2.0 (where E - 2 = 0) with 4 lead sites each side
        V_scat = np.concatenate([np.zeros(4), V, np.zeros(4)])
        T, R, wdrift, _, _, _ = scatter_discrete_dispersion(2.0, dx, V_scat)
        trans_band_center.append(T)
        lyapunov_band_center.append(float(-math.log(max(T, 1e-300)) / (2.0 * N)))

    return {
        "N": N,
        "beta": beta,
        "lambda_critical": 2.0 * t_hop,
        "lambdas": [round(float(x), 4) for x in lambdas],
        "mean_ipr": mean_ipr,
        "min_ipr": min_ipr,
        "max_ipr": max_ipr,
        "trans_band_center": trans_band_center,
        "lyapunov_band_center": lyapunov_band_center,
    }


def fibonacci_sequence(n_sites: int, va: float, vb: float) -> np.ndarray:
    """Generate Fibonacci quasicrystal potential sequence A -> AB, B -> A truncated to n_sites."""
    s = "A"
    while len(s) < n_sites:
        s = "".join("AB" if ch == "A" else "A" for ch in s)
    return np.array([va if ch == "A" else vb for ch in s[:n_sites]], dtype=np.float64)


def run_length_scaling(trials: int = 80):
    """Compare Anderson monomer, Random-Dimer (on & off resonance), and Fibonacci scaling across L."""
    rng = np.random.default_rng(20261205)
    dx = 1.0 / math.sqrt(2.0)  # t_hop = 1.0, 2*dx^2 = 1.0
    va, vb = 0.0, 1.0
    E_dimer = 2.0 + vb   # 3.0: exact trace(M_b) = 0 -> M_b^2 = -I
    E_off = 2.4          # generic off-resonance energy

    lengths = [10, 20, 40, 80, 160, 320]
    results = {
        "lengths": lengths,
        "E_dimer_res": E_dimer,
        "E_off_res": E_off,
        "monomer_at_Edimer": {"mean_logT": [], "mean_T": [], "typ_T": [], "lyapunov": []},
        "dimer_at_Edimer": {"mean_logT": [], "mean_T": [], "typ_T": [], "lyapunov": []},
        "dimer_off_res": {"mean_logT": [], "mean_T": [], "typ_T": [], "lyapunov": []},
        "fibonacci_at_Edimer": {"T": [], "lyapunov": []},
        "fibonacci_at_Eoff": {"T": [], "lyapunov": []},
        "max_wronskian_drift": 0.0,
        "max_smatrix_unitarity_err": 0.0,
    }

    max_wdrift = 0.0
    max_serr = 0.0
    for L in lengths:
        # 1. Uncorrelated Anderson monomers
        logT_mono, T_mono = [], []
        # 2. Random dimers at exact resonance E = 2 + vb
        logT_dim_on, T_dim_on = [], []
        # 3. Random dimers off resonance E = 2.4
        logT_dim_off, T_dim_off = [], []

        n_pairs = L // 2
        for _ in range(trials):
            V_m = rng.choice([va, vb], size=L)
            V_m_pad = np.concatenate([np.zeros(4), V_m, np.zeros(4)])
            Tm, _, serr1, _, _ = scatter_s_matrix_redheffer(E_dimer, dx, V_m_pad)
            _, _, wd1, _, _, _ = scatter_discrete_dispersion(E_dimer, dx, V_m_pad)
            max_wdrift = max(max_wdrift, wd1)
            max_serr = max(max_serr, serr1)
            T_mono.append(Tm)
            logT_mono.append(math.log(max(Tm, 1e-300)))

            pair_vals = rng.choice([va, vb], size=n_pairs)
            V_d = np.repeat(pair_vals, 2)
            V_d_pad = np.concatenate([np.zeros(4), V_d, np.zeros(4)])
            Td_on, _, serr2, _, _ = scatter_s_matrix_redheffer(E_dimer, dx, V_d_pad)
            Td_off, _, serr3, _, _ = scatter_s_matrix_redheffer(E_off, dx, V_d_pad)
            max_serr = max(max_serr, serr2, serr3)
            T_dim_on.append(Td_on)
            logT_dim_on.append(math.log(max(Td_on, 1e-300)))
            T_dim_off.append(Td_off)
            logT_dim_off.append(math.log(max(Td_off, 1e-300)))

        results["monomer_at_Edimer"]["mean_T"].append(float(np.mean(T_mono)))
        results["monomer_at_Edimer"]["mean_logT"].append(float(np.mean(logT_mono)))
        results["monomer_at_Edimer"]["typ_T"].append(float(math.exp(np.mean(logT_mono))))
        results["monomer_at_Edimer"]["lyapunov"].append(float(-np.mean(logT_mono) / (2.0 * L)))

        results["dimer_at_Edimer"]["mean_T"].append(float(np.mean(T_dim_on)))
        results["dimer_at_Edimer"]["mean_logT"].append(float(np.mean(logT_dim_on)))
        results["dimer_at_Edimer"]["typ_T"].append(float(math.exp(np.mean(logT_dim_on))))
        results["dimer_at_Edimer"]["lyapunov"].append(float(-np.mean(logT_dim_on) / (2.0 * L)))

        results["dimer_off_res"]["mean_T"].append(float(np.mean(T_dim_off)))
        results["dimer_off_res"]["mean_logT"].append(float(np.mean(logT_dim_off)))
        results["dimer_off_res"]["typ_T"].append(float(math.exp(np.mean(logT_dim_off))))
        results["dimer_off_res"]["lyapunov"].append(float(-np.mean(logT_dim_off) / (2.0 * L)))

        # 4. Deterministic Fibonacci quasicrystal: contrast gap (E=3.0) vs near-critical state (E=2.4)
        V_fib = fibonacci_sequence(L, va, vb)
        V_fib_pad = np.concatenate([np.zeros(4), V_fib, np.zeros(4)])
        Tfib_gap, _, serr4, _, _ = scatter_s_matrix_redheffer(E_dimer, dx, V_fib_pad)
        Tfib_crit, _, serr5, _, _ = scatter_s_matrix_redheffer(E_off, dx, V_fib_pad)
        _, _, wd4, _, _, _ = scatter_discrete_dispersion(E_dimer, dx, V_fib_pad)
        max_wdrift = max(max_wdrift, wd4)
        max_serr = max(max_serr, serr4, serr5)
        results["fibonacci_at_Edimer"]["T"].append(Tfib_gap)
        results["fibonacci_at_Edimer"]["lyapunov"].append(float(-math.log(max(Tfib_gap, 1e-300)) / (2.0 * L)))
        results["fibonacci_at_Eoff"]["T"].append(Tfib_crit)
        results["fibonacci_at_Eoff"]["lyapunov"].append(float(-math.log(max(Tfib_crit, 1e-300)) / (2.0 * L)))

    results["max_wronskian_drift"] = max_wdrift
    results["max_smatrix_unitarity_err"] = max_serr
    return results


def run_fibonacci_spectrum(L: int = 320):
    """Map Fibonacci Cantor spectral gaps vs critical states across E using Redheffer S-matrix."""
    dx = 1.0 / math.sqrt(2.0)  # t_hop = 1.0
    V_fib = fibonacci_sequence(L, 0.0, 1.0)
    H = build_tridiag_hamiltonian(V_fib, 1.0)
    evals, evecs = np.linalg.eigh(H)

    # Gap bracketing E = 3.0 and nearest eigenstate to E = 2.4
    idx_above_3 = int(np.searchsorted(evals, 3.0))
    gap_low = float(evals[idx_above_3 - 1])
    gap_high = float(evals[idx_above_3])
    dist_3 = float(min(abs(3.0 - gap_low), abs(gap_high - 3.0)))
    nearest_2p4 = float(evals[np.argmin(np.abs(evals - 2.4))])
    dist_2p4 = float(abs(2.4 - nearest_2p4))

    V_pad = np.concatenate([np.zeros(4), V_fib, np.zeros(4)])
    E_scan = np.linspace(0.25, 3.85, 361)
    T_scan = [scatter_s_matrix_redheffer(float(E), dx, V_pad)[0] for E in E_scan]
    return {
        "L": L,
        "gap_around_3": [gap_low, gap_high],
        "dist_to_E3": dist_3,
        "nearest_eig_to_E2p4": nearest_2p4,
        "dist_to_E2p4": dist_2p4,
        "E_scan": [round(float(e), 4) for e in E_scan],
        "T_scan": T_scan,
    }


def run_pillar1(out_dir: str = "/root/qm_project/phase3_results"):
    os.makedirs(out_dir, exist_ok=True)
    aah = run_aah_transition()
    scaling = run_length_scaling()
    fib_spec = run_fibonacci_spectrum()
    data = {"aah": aah, "scaling": scaling, "fibonacci_spectrum": fib_spec}
    out_path = os.path.join(out_dir, "pillar1_localization.json")
    with open(out_path, "w") as f:
        json.dump(data, f, indent=2)
    print(f"[Pillar 1] Saved {out_path}")
    print(f"  AAH mean IPR: lam=0.4 -> {aah['mean_ipr'][2]:.4f}, lam=2.0 -> {aah['mean_ipr'][18]:.4f}, lam=3.6 -> {aah['mean_ipr'][34]:.4f}")
    print(
        f"  L=320: Monomer <T>={scaling['monomer_at_Edimer']['mean_T'][-1]:.3e}, "
        f"T_typ={scaling['monomer_at_Edimer']['typ_T'][-1]:.3e} | "
        f"Dimer(res) <T>={scaling['dimer_at_Edimer']['mean_T'][-1]:.4f} | "
        f"Fib(gap E=3.0)={scaling['fibonacci_at_Edimer']['T'][-1]:.3e}, "
        f"Fib(crit E=2.4)={scaling['fibonacci_at_Eoff']['T'][-1]:.4f}"
    )
    print(f"  Redheffer S-matrix max unitarity err = {scaling['max_smatrix_unitarity_err']:.2e}")
    return data


if __name__ == "__main__":
    run_pillar1()
