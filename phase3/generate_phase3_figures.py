"""Generate 5 publication-quality 300-DPI figures for Phase 3 QM Research."""

import json
import math
import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10,
    "axes.titlesize": 11,
    "axes.labelsize": 10,
    "legend.fontsize": 8.5,
    "figure.dpi": 300,
    "axes.grid": True,
    "grid.alpha": 0.25,
})

RES_DIR = "/root/qm_project/phase3_results"
FIG_DIR = "/root/qm_project/paper/figures"
os.makedirs(FIG_DIR, exist_ok=True)


def fig1_localization():
    with open(f"{RES_DIR}/pillar1_localization.json") as f:
        d = json.load(f)
    aah = d["aah"]
    sc = d["scaling"]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.3))

    lams = np.array(aah["lambdas"])
    ax1.plot(lams, aah["mean_ipr"], "o-", color="#1f4e79", lw=2, ms=3.5, label="Mean IPR (all $N=233$ states)")
    ax1.plot(lams, aah["max_ipr"], "--", color="#c0392b", lw=1.4, label="Max IPR")
    ax1.axvline(2.0, color="#111111", ls=":", lw=1.5, label=r"Self-dual critical $\lambda_c = 2t$")
    ax1.set_xlabel(r"Quasiperiodic modulation $\lambda / t$")
    ax1.set_ylabel("Inverse Participation Ratio (IPR)")
    ax1.set_title("Aubry–André–Harper Metal–Insulator Transition")
    ax1.legend(loc="upper left")

    Ls = np.array(sc["lengths"])
    ax2.semilogy(Ls, sc["dimer_at_Edimer"]["mean_T"], "s-", color="#1e8449", lw=2.2, ms=5,
                 label=r"Random-Dimer ($E_{\mathrm{res}}=3.0$, $M_b^2=-I$)")
    ax2.semilogy(Ls, sc["fibonacci_at_Eoff"]["T"], "P-", color="#2980b9", lw=1.7, ms=5,
                 label=r"Fibonacci Critical State ($E=2.4$)")
    ax2.semilogy(Ls, sc["dimer_off_res"]["typ_T"], "d--", color="#d35400", lw=1.6, ms=4.5,
                 label=r"Random-Dimer off-res $T_{\mathrm{typ}}$ ($E=2.4$)")
    ax2.semilogy(Ls, sc["monomer_at_Edimer"]["mean_T"], "o:", color="#e74c3c", lw=1.5, ms=4,
                 label=r"Anderson Monomers $\langle T \rangle$")
    ax2.semilogy(Ls, sc["monomer_at_Edimer"]["typ_T"], "o-", color="#c0392b", lw=2.0, ms=4.5,
                 label=r"Anderson Monomers $T_{\mathrm{typ}}=e^{-2\gamma_L L}$")
    ax2.semilogy(Ls, sc["fibonacci_at_Edimer"]["T"], "^-", color="#8e44ad", lw=1.7, ms=5,
                 label=r"Fibonacci Cantor Gap ($E=3.0$)")
    ax2.set_xlabel("System length $L$ (sites)")
    ax2.set_ylabel("Transmission $T(L)$")
    ax2.set_title("Dimer Delocalization vs. Disorder & Cantor Gap")
    ax2.legend(loc="lower left", fontsize=7.3)

    fig.tight_layout()
    out = f"{FIG_DIR}/phase3_localization_dimer.png"
    fig.savefig(out, dpi=300)
    plt.close(fig)
    print(f"[Fig 1] {out}")


def fig2_broadband():
    with open(f"{RES_DIR}/pillar2_broadband.json") as f:
        d = json.load(f)
    x = np.array(d["x"])
    E = np.array(d["E_scan"])

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.3))
    colors = {
        "rect": ("#7f8c8d", "--", "Uniform Rectangle ($A=15.0$)"),
        "mono_16": ("#c0392b", "-", "Monochromatic Opt ($E=1.0$)"),
        "broadband_16": ("#1f4e79", "-", "Broadband Min-Max Opt ($[0.85,1.15]$)"),
        "smooth_4": ("#1e8449", "-.", "Smooth 4-Mode Opt"),
    }
    for key, (col, ls, lbl) in colors.items():
        ax1.plot(x, d["profiles"][key], color=col, ls=ls, lw=1.8, label=lbl)
    ax1.set_xlim(-1.8, 1.8)
    ax1.set_ylim(-4, 155)
    ax1.set_xlabel("Position $x$")
    ax1.set_ylabel(r"Potential $V(x) \geq 0$")
    ax1.set_title("Equal-Area ($A=15.0, W=3.00$) Barriers")
    ax1.legend(loc="upper left", fontsize=7.5)

    for key, (col, ls, lbl) in colors.items():
        T_arr = np.maximum(np.array(d["spectra"][key]), 1e-9)
        ax2.semilogy(E, T_arr, color=col, ls=ls, lw=1.8, label=lbl)
    T_delta = 1.0 / (1.0 + (15.0 ** 2) / (2.0 * E))
    ax2.semilogy(E, T_delta, ":", color="#111111", lw=1.4, label=r"Dirac-delta limit $15\,\delta(x)$")
    ax2.axvspan(0.85, 1.15, color="#d6eaf8", alpha=0.45, label="Target passband $[0.85, 1.15]$")
    ax2.set_xlabel("Incident Energy $E$")
    ax2.set_ylabel("Transmission $T(E)$")
    ax2.set_ylim(1e-8, 1.8)
    ax2.set_title("Broadband Passband Transmission Spectrum")
    ax2.legend(loc="lower right", fontsize=7.5)

    fig.tight_layout()
    out = f"{FIG_DIR}/phase3_broadband_inverse.png"
    fig.savefig(out, dpi=300)
    plt.close(fig)
    print(f"[Fig 2] {out}")


def fig3_floquet():
    with open(f"{RES_DIR}/pillar3_floquet_tdse.json") as f:
        d = json.load(f)
    cdt = d["cdt"]
    pat = d["pat"]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.3))
    u = np.array(cdt["u_grid"])
    ax1.plot(u, cdt["min_P_left"], "o-", color="#1f4e79", lw=2, ms=4, label=r"$\min_t P_{\mathrm{left}}(t)$ (TDSE)")
    ax1.plot(u, cdt["mean_P_left"], "--", color="#27ae60", lw=1.5, label=r"$\langle P_{\mathrm{left}}(t) \rangle$")
    ax1.axvline(2.4048, color="#c0392b", ls=":", lw=1.5, label=r"First $J_0$ root ($u = 2.405$)")
    ax1.set_xlabel(r"Dimensionless drive $u = 2 F_0 d_{\mathrm{eff}} / \omega$")
    ax1.set_ylabel("Left-Well Survival Probability")
    ax1.set_title("Coherent Destruction of Tunneling (CDT)")
    ax1.legend(loc="upper right")

    k = np.array(pat["k_grid"])
    for key, col, lbl in [
        ("alpha_0.0", "#7f8c8d", r"Static ($\alpha = 0$)"),
        ("alpha_0.6", "#c0392b", r"Driven ($\alpha = 0.6, \omega = 2.0$)"),
    ]:
        if key in pat["sideband_normalized"]:
            ax2.semilogy(k, np.maximum(np.array(pat["sideband_normalized"][key]), 1e-6),
                         color=col, lw=1.8, label=lbl)
    for n in [0, 1, 2, 3]:
        kn = math.sqrt(2.0 * (pat["E0"] + n * pat["omega"]))
        ax2.axvline(kn, color="#1f4e79", ls=":", alpha=0.6)
        ax2.text(kn + 0.04, 0.35, f"$E_0+{n}\\omega$" if n > 0 else "$E_0$", fontsize=7.8, color="#1f4e79")
    ax2.set_xlabel("Transmitted Wavenumber $k$")
    ax2.set_ylabel("Normalized Sideband Power")
    ax2.set_title("Photon-Assisted Tunneling (PAT) Sidebands")
    ax2.legend(loc="lower right")

    fig.tight_layout()
    out = f"{FIG_DIR}/phase3_floquet_cdt_pat.png"
    fig.savefig(out, dpi=300)
    plt.close(fig)
    print(f"[Fig 3] {out}")


def fig4_2d_peierls():
    with open(f"{RES_DIR}/pillar4_2d_peierls.json") as f:
        d = json.load(f)
    sim2d = d["sim2d"]
    ab = d["aharonov_bohm"]

    fig, axes = plt.subplots(1, 3, figsize=(13.0, 4.1))
    x_ds = np.array(sim2d["x"])[::2]
    y_ds = np.array(sim2d["y"])[::2]

    for ax, key, title in [
        (axes[0], "slab_2d", f"2D Slab ($P_T={sim2d['results']['slab_2d']['P_trans']:.3f}$)"),
        (axes[1], "nozzle_2d", f"2D Nozzle ($P_T={sim2d['results']['nozzle_2d']['P_trans']:.3f}$)"),
    ]:
        dens = np.array(sim2d["densities"][key]).T
        pot = np.array(sim2d["potentials"][key]).T
        ax.imshow(dens, origin="lower", aspect="auto",
                  extent=[x_ds[0], x_ds[-1], y_ds[0], y_ds[-1]], cmap="inferno")
        ax.contour(x_ds, y_ds, pot, levels=[2.0, 5.0], colors="cyan", linewidths=0.8, alpha=0.8)
        ax.set_xlabel("$x$")
        ax.set_ylabel("$y$")
        ax.set_title(title)

    axes[2].plot(ab["flux_ratio"], ab["T_transmission"], color="#1f4e79", lw=2.0)
    axes[2].axvline(0.5, color="#c0392b", ls=":", lw=1.3, label=r"Destructive $\Phi/\Phi_0 = 0.5$")
    axes[2].axvline(1.5, color="#c0392b", ls=":", lw=1.3)
    axes[2].set_ylim(-0.04, 1.06)
    axes[2].set_yticks([0.0, 0.2, 0.4, 0.6, 0.8, 1.0])
    axes[2].set_xlabel(r"Magnetic Flux $\Phi / \Phi_0$")
    axes[2].set_ylabel("Landauer Transmission $T(\\Phi)$")
    axes[2].set_title("Peierls Aharonov–Bohm Ring")
    axes[2].legend(loc="lower right", fontsize=8)

    fig.tight_layout()
    out = f"{FIG_DIR}/phase3_2d_peierls_ab.png"
    fig.savefig(out, dpi=300)
    plt.close(fig)
    print(f"[Fig 4] {out}")


def fig5_field_emission():
    with open(f"{RES_DIR}/pillar5_field_emission.json") as f:
        d = json.load(f)
    F = np.array(d["fields"])
    invF = np.array(d["inv_fields"])

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.3))
    styles = {
        "triangular_fn": ("#7f8c8d", "--", "Triangular Fowler–Nordheim"),
        "schottky_nordheim": ("#1f4e79", "-", "Schottky–Nordheim (Image)"),
        "defect_cavity": ("#c0392b", "-", "Resonant Defect Cavity"),
        "bragg_emitter": ("#1e8449", "-.", "Bragg-Modulated Emitter"),
    }
    for k, (col, ls, lbl) in styles.items():
        ax1.semilogy(F, np.maximum(np.array(d["J_curves"][k]), 1e-15), color=col, ls=ls, lw=1.9, label=lbl)
        ax2.plot(invF, d["fn_log_J_over_F2"][k], color=col, ls=ls, lw=1.9, label=lbl)

    ax1.set_xlabel("Electric Field $F$")
    ax1.set_ylabel(r"3D Supply Emission Current $J_{\mathrm{3D}}(F)$")
    ax1.set_title("3D Planar Murphy–Good Field Emission $J_{\\mathrm{3D}}(F)$")
    ax1.legend(loc="lower right", fontsize=8)

    ax2.set_xlabel("Inverse Field $1 / F$")
    ax2.set_ylabel(r"$\ln(J_{\mathrm{3D}} / F^2)$")
    ax2.set_title("Fowler–Nordheim Plot & Resonant Nonlinearity")
    ax2.legend(loc="lower left", fontsize=8)

    fig.tight_layout()
    out = f"{FIG_DIR}/phase3_field_emission_fn.png"
    fig.savefig(out, dpi=300)
    plt.close(fig)
    print(f"[Fig 5] {out}")


if __name__ == "__main__":
    fig1_localization()
    fig2_broadband()
    fig3_floquet()
    fig4_2d_peierls()
    fig5_field_emission()
    print("[+] All 5 Phase 3 figures generated.")
