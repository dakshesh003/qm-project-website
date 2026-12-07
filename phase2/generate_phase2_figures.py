#!/usr/bin/env python3
"""Generate 300-DPI publication figures for Phase 2 QM Research."""

import json
import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

RES_DIR = "/root/qm_project/phase2_results"
FIG_DIR = "/root/qm_project/paper/figures"
os.makedirs(FIG_DIR, exist_ok=True)

plt.rcParams.update({
    "font.size": 10,
    "axes.titlesize": 11,
    "axes.labelsize": 10,
    "legend.fontsize": 8.5,
    "figure.dpi": 300,
})


def fig1_breit_wigner():
    d = json.load(open(os.path.join(RES_DIR, "pillar1_anomalies.json")))
    Es = np.array(d["energy_grid"])
    T_9634 = np.array(d["T_best_9634_sweep"])
    T_typ = np.array(d["T_typical_sweep"])
    T_rect = np.array(d["T_rect_eq_sweep"])
    x = np.array(d["x_grid"])
    V_9634 = np.array(d["V_best_9634"])

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.5, 4.4))

    ax1.semilogy(Es, np.clip(T_9634, 1e-10, 1.0), color="#d62728", lw=1.8, label="Anomaly #9634 (Resonant Peak T=0.898)")
    ax1.semilogy(Es, np.clip(T_typ, 1e-10, 1.0), color="#1f77b4", lw=1.2, alpha=0.8, label="Typical Disordered Barrier")
    ax1.semilogy(Es, np.clip(T_rect, 1e-10, 1.0), color="#222222", ls="--", lw=1.4, label="Equal-Area Rectangle (A=10.89)")
    ax1.axvline(0.991, color="#d62728", ls=":", alpha=0.6)
    ax1.set_xlim(0.2, 2.2)
    ax1.set_ylim(1e-8, 1.8)
    ax1.set_xlabel("Incident Energy $E$")
    ax1.set_ylabel("Transmission Probability $T(E)$")
    ax1.set_title("Breit-Wigner Resonance Spectroscopy")
    ax1.grid(True, alpha=0.25)
    ax1.legend(loc="lower right")

    ax2.plot(x, V_9634, color="#1f77b4", lw=1.5, label="Anomaly #9634 $V(x)$")
    ax2.fill_between(x, 1.0, V_9634, where=(V_9634 > 1.0), color="#d62728", alpha=0.18, label="Forbidden ($V > E$)")
    ax2.fill_between(x, V_9634, 1.0, where=(V_9634 < 1.0) & (np.abs(x) <= 1.5), color="#2ca02c", alpha=0.25, label="Internal Quasi-Well ($V < E$)")
    ax2.axhline(1.0, color="k", ls="--", lw=1.0, label="Incident Energy $E=1.0$")
    ax2.set_xlim(-2.2, 2.2)
    ax2.set_xlabel("Position $x$")
    ax2.set_ylabel("Potential $V(x)$")
    ax2.set_title("Quasi-Bound Defect Cavities in Anomaly #9634")
    ax2.grid(True, alpha=0.25)
    ax2.legend(loc="upper right")

    plt.tight_layout()
    plt.savefig(os.path.join(FIG_DIR, "phase2_breit_wigner_spectroscopy.png"), dpi=300)
    plt.close()


def fig2_wavepacket_dwell():
    d = json.load(open(os.path.join(RES_DIR, "pillar1_anomalies.json")))["wavepacket"]
    t = np.array(d["times"])
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.5, 4.3))

    ax1.plot(t, d["best_core"], color="#d62728", lw=2.0, label=f"Anomaly #9634 (dwell={d['summary']['best_dwell']:.3f})")
    ax1.plot(t, d["rect_core"], color="#222222", ls="--", lw=1.5, label=f"Equal-Area Rect (dwell={d['summary']['rect_dwell']:.3f})")
    ax1.plot(t, d["typ_core"], color="#1f77b4", ls="-.", lw=1.4, label=f"Typical Disorder (dwell={d['summary']['typ_dwell']:.3f})")
    ax1.set_xlabel("Time $t$")
    ax1.set_ylabel("Core Trapping Probability $\\int_{-1.5}^{1.5} |\\Psi(x,t)|^2 dx$")
    ax1.set_title("Crank-Nicolson Resonant Dwell-Time Trapping")
    ax1.grid(True, alpha=0.25)
    ax1.legend()

    ax2.semilogy(t, np.clip(d["best_trans"], 1e-9, 1.0), color="#d62728", lw=2.0, label="Anomaly #9634 Transmitted")
    ax2.semilogy(t, np.clip(d["rect_trans"], 1e-9, 1.0), color="#222222", ls="--", lw=1.5, label="Equal-Area Rect Transmitted")
    ax2.semilogy(t, np.clip(d["typ_trans"], 1e-9, 1.0), color="#1f77b4", ls="-.", lw=1.4, label="Typical Disorder Transmitted")
    ax2.set_xlabel("Time $t$")
    ax2.set_ylabel("Cumulative Transmitted Probability")
    ax2.set_title(f"TDSE Wavepacket Escape (Norm Drift {d['summary']['best_norm_drift']:.1e})")
    ax2.set_ylim(1e-8, 0.1)
    ax2.grid(True, alpha=0.25)
    ax2.legend()

    plt.tight_layout()
    plt.savefig(os.path.join(FIG_DIR, "phase2_wavepacket_dwell.png"), dpi=300)
    plt.close()


def fig3_inverse_design():
    d = json.load(open(os.path.join(RES_DIR, "pillar2_inverse_design.json")))
    x = np.array(d["x"])
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.5, 4.4))

    ax1.plot(x, d["rect"]["V"], "k--", lw=1.5, label=f"Rectangle ($T={d['rect']['T']:.1e}$, $\\gamma={d['rect']['gamma']:.2f}$)")
    ax1.plot(x, d["nonneg_opt"]["V"], color="#2ca02c", lw=1.8, label=f"Inverse Design $V\\geq 0$ ($T={d['nonneg_opt']['T']:.3f}$, $\\gamma={d['nonneg_opt']['gamma']:.2f}$)")
    ax1.plot(x, d["signed_opt"]["V"], color="#9467bd", lw=1.3, alpha=0.85, label=f"Inverse Design Signed ($T={d['signed_opt']['T']:.3f}$)")
    ax1.axhline(1.0, color="#d62728", ls=":", lw=1.0, label="$E=1.0$")
    ax1.set_xlim(-2.2, 2.2)
    ax1.set_xlabel("Position $x$")
    ax1.set_ylabel("Potential $V(x)$")
    ax1.set_title("Equal-Area ($A=15.0$) Inverse-Designed Barriers")
    ax1.grid(True, alpha=0.25)
    ax1.legend(fontsize=8)

    iters = np.arange(len(d["nonneg_opt"]["hist_T"])) * 10
    ax2.semilogy(iters, d["nonneg_opt"]["hist_T"], color="#2ca02c", lw=2.0, label="Non-Negative ($V\\geq 0$) $T$")
    ax2.semilogy(iters, d["signed_opt"]["hist_T"], color="#9467bd", lw=1.8, label="Signed $V$ $T$")
    ax2.axhline(d["rect"]["T"], color="k", ls="--", lw=1.2, label="Rectangle Baseline $T$")
    ax2.set_xlabel("Optimization Iteration")
    ax2.set_ylabel("Best Transmission $T$ (Log Scale)")
    ax2.set_title("Coherent Interference Optimization ($3.98\\times 10^6\\times$ Gain)")
    ax2.grid(True, alpha=0.25)
    ax2.legend()

    plt.tight_layout()
    plt.savefig(os.path.join(FIG_DIR, "phase2_inverse_design_wkb.png"), dpi=300)
    plt.close()


def fig4_pt_symmetry():
    d = json.load(open(os.path.join(RES_DIR, "pillar3_pt_symmetry.json")))
    g = np.array(d["gammas"])
    g_ep = d["gamma_ep"]
    v2 = np.array(d["V2_vals"])

    fig, (ax1, ax2, ax3) = plt.subplots(1, 3, figsize=(13.8, 4.1))

    ax1.plot(g, d["e0_real"], color="#1f77b4", lw=1.8, label="$\\mathrm{Re}(E_0)$")
    ax1.plot(g, d["e1_real"], color="#d62728", lw=1.8, label="$\\mathrm{Re}(E_1)$")
    ax1.axvline(g_ep, color="k", ls="--", lw=1.1, label=f"$\\gamma_{{EP}}={g_ep:.4f}$")
    ax1.set_xlabel("Gain/Loss Strength $\\gamma$")
    ax1.set_ylabel("Real Energy")
    ax1.set_title("Eigenvalue Coalescence")
    ax1.grid(True, alpha=0.25)
    ax1.legend()

    ax2.plot(g, d["e0_imag"], color="#1f77b4", lw=1.8, label="$\\mathrm{Im}(E_0)$")
    ax2.plot(g, d["e1_imag"], color="#d62728", lw=1.8, label="$\\mathrm{Im}(E_1)$")
    ax2.plot(g, d["overlap01"], color="#2ca02c", ls="-.", lw=1.4, label="$|\\langle\\psi_0|\\psi_1\\rangle|$")
    ax2.axvline(g_ep, color="k", ls="--", lw=1.1)
    ax2.set_xlabel("Gain/Loss Strength $\\gamma$")
    ax2.set_ylabel("Imaginary Energy / Overlap")
    ax2.set_title("Spontaneous $\\mathcal{PT}$ Breaking")
    ax2.grid(True, alpha=0.25)
    ax2.legend(fontsize=8)

    ax3.semilogy(v2, np.clip(d["R_L"], 1e-6, 20), color="#1f77b4", lw=1.8, label="Left Reflectance $R_L$")
    ax3.semilogy(v2, np.clip(d["R_R"], 1e-6, 20), color="#d62728", lw=1.8, label="Right Reflectance $R_R$")
    ax3.semilogy(v2, np.clip(d["T_pt_scatter"], 1e-6, 20), color="#2ca02c", ls="--", lw=1.6, label="Transmission $T$")
    ax3.axvline(d["unidir_point"]["V2"], color="k", ls=":", lw=1.1, label=f"$V_2=V_1={d['V1']}$ ($R_L={d['unidir_point']['R_L']:.1e}$)")
    ax3.set_xlabel("Imaginary Modulation $V_2$")
    ax3.set_ylabel("Scattering Coefficient")
    ax3.set_title("Unidirectional Invisibility ($R_L \\neq R_R$)")
    ax3.grid(True, alpha=0.25)
    ax3.legend(fontsize=7.5)

    plt.tight_layout()
    plt.savefig(os.path.join(FIG_DIR, "phase2_pt_unidirectional.png"), dpi=300)
    plt.close()


def fig5_stark():
    d = json.load(open(os.path.join(RES_DIR, "pillar4_stark.json")))
    F = np.array(d["fields"])
    shifts = np.array(d["stark_shift"])
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.0, 4.2))

    ax1.plot(F, shifts, "o-", color="#1f77b4", ms=4, lw=1.6, label="Exact $\\Delta E_0(F)$")
    ax1.plot(F[:10], -0.5 * d["polarizability_alpha"] * (F[:10] ** 2), "r--", lw=1.3,
             label=f"Quadratic Fit ($\\alpha={d['polarizability_alpha']:.3f}$)")
    ax1.set_xlabel("Electric Field $F$")
    ax1.set_ylabel("Ground-State Energy Shift $\\Delta E_0$")
    ax1.set_title("Quadratic-to-Linear Stark Crossover")
    ax1.grid(True, alpha=0.25)
    ax1.legend()

    ax2.plot(F, d["tunnel_tail_prob"], "s-", color="#d62728", ms=4, lw=1.6, label="Right-Barrier Escape $P(x > 1.5)$")
    ax2_r = ax2.twinx()
    ax2_r.plot(F, d["dipole_x"], "^--", color="#2ca02c", ms=4, lw=1.4, label="Dipole $\\langle x \\rangle$")
    ax2.set_xlabel("Electric Field $F$")
    ax2.set_ylabel("Escaped Probability $P(x > 1.5)$", color="#d62728")
    ax2_r.set_ylabel("Expectation Position $\\langle x \\rangle$", color="#2ca02c")
    ax2.set_title("Field-Induced Ionization Threshold")
    ax2.grid(True, alpha=0.25)

    plt.tight_layout()
    plt.savefig(os.path.join(FIG_DIR, "phase2_stark_crossover.png"), dpi=300)
    plt.close()


if __name__ == "__main__":
    fig1_breit_wigner()
    fig2_wavepacket_dwell()
    fig3_inverse_design()
    fig4_pt_symmetry()
    fig5_stark()
    print("[+] Generated all 5 Phase 2 publication figures in", FIG_DIR)
