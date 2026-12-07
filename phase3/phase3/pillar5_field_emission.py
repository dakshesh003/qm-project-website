"""Phase 3 Pillar 5: Field-Emission J(F, T) Curves & Exact Rational Lean 4 Certificate Exporter."""

from fractions import Fraction
import json
import math
import os
import numpy as np
from .core import scatter_discrete_dispersion


def supply_3d_planar(E: float, E_fermi: float, kT: float) -> float:
    """3D planar-emitter supply function (kT / (2*pi^2)) * ln(1 + exp((E_fermi - E)/kT)) (hbar=m=1)."""
    x = (E_fermi - E) / kT
    pref = kT / (2.0 * (math.pi ** 2))
    if x > 50.0:
        return pref * x
    if x < -50.0:
        return pref * math.exp(x)
    return pref * math.log1p(math.exp(x))


def fermi_dirac_1d(E: float, E_fermi: float, kT: float) -> float:
    """1D Landauer Fermi-Dirac occupancy / (2*pi) (hbar=m=1)."""
    x = (E - E_fermi) / kT
    if x > 50.0:
        return 0.0
    if x < -50.0:
        return 1.0 / (2.0 * math.pi)
    return 1.0 / (2.0 * math.pi * (1.0 + math.exp(x)))


def build_emission_barrier(shape: str, F: float, x: np.ndarray, V0: float = 4.5, W: float = 2.0):
    """Construct field-emission barrier profiles (Fowler-Nordheim, Schottky-Nordheim, Cavity)."""
    # Emitter region x < 0 has V = 0 (conduction band bottom); barrier starts at x = 0
    V = np.zeros_like(x)
    m = x >= 0.0
    if shape == "triangular_fn":
        V[m] = np.maximum(V0 - F * x[m], 0.0)
    elif shape == "schottky_nordheim":
        # Image-charge rounding V(x) = V0 - F*x - q_img / (x + x_reg) clamped at 0
        q_img = 0.35
        V_raw = V0 - F * x[m] - q_img / (x[m] + 0.12)
        V[m] = np.maximum(V_raw, 0.0)
    elif shape == "rectangular_clamped":
        # Rectangular barrier of same static width W, lowered by field F*x
        in_b = (x >= 0.0) & (x <= W)
        V[in_b] = np.maximum(V0 - 0.5 * F * x[in_b], 0.0)
    elif shape == "defect_cavity":
        # Tilted barrier hosting a localized sub-barrier quantum well / defect at x ~ 0.9
        V_base = np.maximum(V0 - F * x[m], 0.0)
        xm = x[m]
        defect = -4.2 * np.exp(-((xm - 0.85) ** 2) / (2.0 * 0.14 ** 2))
        V[m] = np.where(xm < V0 / max(F, 0.2), V_base + defect, V_base)
    elif shape == "bragg_emitter":
        # Multi-layer resonant Bragg modulation on top of field-emission ramp
        V_base = np.maximum(V0 - F * x[m], 0.0)
        xm = x[m]
        mod = 2.2 * np.cos(4.8 * xm) * np.exp(-((xm - 1.1) ** 2) / (2.0 * 0.8 ** 2))
        V[m] = np.where(xm < V0 / max(F, 0.2), np.maximum(V_base + mod, 0.0), V_base)
    return V


def run_field_emission_curves():
    """Compute 3D Murphy-Good J_3D(F) (with ln(J/F^2)) and 1D Landauer J_1D(F) (with ln(J/F))."""
    dx = 0.025
    x = np.arange(-1.0, 13.0 + 1e-9, dx)
    E_fermi = 1.2
    kT = 0.08
    E_grid = np.linspace(0.05, 2.50, 160)
    dE = float(E_grid[1] - E_grid[0])
    fields = np.linspace(0.45, 2.40, 20)

    shapes = ["triangular_fn", "schottky_nordheim", "defect_cavity", "bragg_emitter"]
    J_curves = {s: [] for s in shapes}
    J_curves_1d = {s: [] for s in shapes}
    fn_x = [float(1.0 / F) for F in fields]
    fn_y = {s: [] for s in shapes}
    fn_y_1d = {s: [] for s in shapes}

    for F in fields:
        for s in shapes:
            V = build_emission_barrier(s, float(F), x)
            # Pad right side with 0 to apply asymptotic plane wave outside field drop
            V_pad = np.concatenate([V, np.zeros(4)])
            J3 = 0.0
            J1 = 0.0
            for E in E_grid:
                T, _, _, _, _, _ = scatter_discrete_dispersion(float(E), dx, V_pad)
                J3 += T * supply_3d_planar(float(E), E_fermi, kT) * dE
                J1 += T * fermi_dirac_1d(float(E), E_fermi, kT) * dE
            J_curves[s].append(float(J3))
            J_curves_1d[s].append(float(J1))
            fn_y[s].append(float(math.log(max(J3, 1e-300) / (F * F))))
            fn_y_1d[s].append(float(math.log(max(J1, 1e-300) / F)))

    return {
        "fields": [round(float(f), 4) for f in fields],
        "inv_fields": fn_x,
        "E_fermi": E_fermi,
        "kT": kT,
        "E_range": [float(E_grid[0]), float(E_grid[-1]), len(E_grid)],
        "J_curves": J_curves,
        "J_curves_1d": J_curves_1d,
        "fn_log_J_over_F2": fn_y,
        "fn_log_J1d_over_F": fn_y_1d,
    }


def frac_pair(fr: Fraction):
    return [int(fr.numerator), int(fr.denominator)]


def cfrac_pair(z):
    return [frac_pair(z[0]), frac_pair(z[1])]


def cmul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def cadd(a, b):
    return (a[0] + b[0], a[1] + b[1])


def csub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def cdiv(a, b):
    d = b[0] * b[0] + b[1] * b[1]
    return ((a[0] * b[0] + a[1] * b[1]) / d, (a[1] * b[0] - a[0] * b[1]) / d)


def solve_linear_q_complex(A, b):
    """Exact Gaussian elimination over Q[i] for small dense matrices."""
    n = len(b)
    M = [[A[i][j] for j in range(n)] + [b[i]] for i in range(n)]
    for col in range(n):
        piv = next(r for r in range(col, n) if M[r][col] != (Fraction(0), Fraction(0)))
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        for j in range(col, n + 1):
            M[col][j] = cdiv(M[col][j], pv)
        for r in range(n):
            if r != col and M[r][col] != (Fraction(0), Fraction(0)):
                fac = M[r][col]
                for j in range(col, n + 1):
                    M[r][j] = csub(M[r][j], cmul(fac, M[col][j]))
    return [M[i][n] for i in range(n)]


def build_phase3_lean_certificates(broadband_json_path: str):
    """Generate exact Q / Q[i] witnesses for Phase 3 Lean 4 verification."""
    # 1. Exact Q[i] Random-Dimer zero-reflection certificate (T = 1, R = 0, B = 0)
    N_rd = 10
    dx_rd = Fraction(1, 2)
    E_rd = Fraction(8, 5)
    cosT = Fraction(3, 5)
    sinT = Fraction(4, 5)
    # coef = 2 + 2*(1/4)*(V - 8/5) = 6/5 + V/2. For V = -12/5, coef = 0 => M^2 = -I!
    V_rd = [
        Fraction(0), Fraction(0),
        Fraction(-12, 5), Fraction(-12, 5),
        Fraction(0), Fraction(0),
        Fraction(-12, 5), Fraction(-12, 5),
        Fraction(0), Fraction(0),
    ]
    psi_re = [Fraction(0)] * N_rd
    psi_im = [Fraction(0)] * N_rd
    psi_re[N_rd - 1] = Fraction(1)
    psi_im[N_rd - 1] = Fraction(0)
    psi_re[N_rd - 2] = cosT
    psi_im[N_rd - 2] = -sinT
    for j in range(N_rd - 2, 0, -1):
        coef = Fraction(2) + Fraction(2) * (dx_rd ** 2) * (V_rd[j] - E_rd)
        psi_re[j - 1] = coef * psi_re[j] - psi_re[j + 1]
        psi_im[j - 1] = coef * psi_im[j] - psi_im[j + 1]

    # Exact A, B solving psi[0] = A + B, psi[1] = A*e^{iT} + B*e^{-iT}
    denom = (Fraction(0), Fraction(2) * sinT)
    p0 = (psi_re[0], psi_im[0])
    p1 = (psi_re[1], psi_im[1])
    eip = (cosT, sinT)
    eim = (cosT, -sinT)
    A_rd = cdiv(csub(p1, cmul(p0, eim)), denom)
    B_rd = cdiv(csub(cmul(p0, eip), p1), denom)

    # 2. Exact Q[i] Crank-Nicolson time-dependent step witness (N = 6)
    N_cn = 6
    t_cn = Fraction(1, 2)
    dt_cn = Fraction(1, 2)
    V_cn = [Fraction(1), Fraction(0), Fraction(3, 2), Fraction(2), Fraction(1, 2), Fraction(1)]
    psi0_cn = [(Fraction(1), Fraction(0)), (Fraction(0), Fraction(1)), (Fraction(-1, 2), Fraction(1, 2)),
               (Fraction(1, 3), Fraction(-1, 4)), (Fraction(0), Fraction(1, 2)), (Fraction(1, 2), Fraction(0))]
    # Build H_cn (real symmetric) and (I +- i*(dt/2)*H)
    alpha = (Fraction(0), dt_cn / 2)
    LHS = [[(Fraction(0), Fraction(0)) for _ in range(N_cn)] for _ in range(N_cn)]
    rhs_vec = [(Fraction(0), Fraction(0)) for _ in range(N_cn)]
    for i in range(N_cn):
        h_diag = (Fraction(2) * t_cn + V_cn[i], Fraction(0))
        LHS[i][i] = cadd((Fraction(1), Fraction(0)), cmul(alpha, h_diag))
        acc = cmul(csub((Fraction(1), Fraction(0)), cmul(alpha, h_diag)), psi0_cn[i])
        if i + 1 < N_cn:
            h_off = (-t_cn, Fraction(0))
            LHS[i][i + 1] = cmul(alpha, h_off)
            acc = csub(acc, cmul(cmul(alpha, h_off), psi0_cn[i + 1]))
        if i > 0:
            h_off = (-t_cn, Fraction(0))
            LHS[i][i - 1] = cmul(alpha, h_off)
            acc = csub(acc, cmul(cmul(alpha, h_off), psi0_cn[i - 1]))
        rhs_vec[i] = acc
    psi1_cn = solve_linear_q_complex(LHS, rhs_vec)

    # 3. Exact Q[i] PT-symmetry unbroken eigenpair witness (N = 3, gamma = 1, lambda = 3)
    # H = [[2 - i, -1, 0], [-1, 2, -1], [0, -1, 2 + i]]
    # Eigenpair: lam = 3, psi = (1, -1 - i, -i) -> check:
    # row0: (2-i)(1) - (-1-i) = 3 = 3*1
    # row1: -1 + 2(-1-i) - (-i) = -3 - i; wait: 3*(-1-i) = -3-3i!
    # Exact eigenvector of (H - 2I) with mu = 1 (lam = 3):
    # (-i - 1) v0 - v1 = 0 => v1 = -(1+i) v0; -v1 + (i - 1) v2 = 0 => v2 = v1 / (i-1) = -(1+i)/(i-1) v0 = -i v0?
    # Check row1 for v0=1, v1=-(1+i), v2=i: -v0 - v2 = -1 - i = 1 * (-(1+i)) = 1*v1! YES! v2 = +i!
    # Check PT(v) = (conj(i), conj(-1-i), conj(1)) = (-i, -1+i, 1) = (-i) * (1, -1-i, i) = (-i) * v!
    pt_cert = {
        "N": 3,
        "t": [1, 1],
        "V_re": [[0, 1], [0, 1], [0, 1]],
        "V_im": [[-1, 1], [0, 1], [1, 1]],
        "lam_re": [3, 1],
        "psi_re": [[1, 1], [-1, 1], [0, 1]],
        "psi_im": [[0, 1], [-1, 1], [1, 1]],
        "u_re": [0, 1],
        "u_im": [-1, 1],
    }

    # 4. Exact Q[i] Peierls 4-site plaquette Hamiltonian with rational phase (3/5 + 4/5 i)
    peierls_cert = {
        "n_sites": 4,
        "t_re": [1, 1],
        "cos_phi": [3, 5],
        "sin_phi": [4, 5],
    }

    # 5. Broadband WKB certificate from Pillar 2 output (bin-averaged to 25 bins on W=3.00, sum=125)
    with open(broadband_json_path) as f:
        p2 = json.load(f)
    x_arr = np.array(p2["x"])
    V_broad = np.array(p2["profiles"]["broadband_16"])
    core_mask = np.abs(x_arr) < 1.5
    V_core = V_broad[core_mask]
    # Bin-average 150 core cells into 25 bins of 6 cells each (dx_cert = 3/25 = 0.12, exact mean = 5.0)
    m_sub = 25
    V_bins = V_core.reshape(m_sub, len(V_core) // m_sub).mean(axis=1)
    # Quantize conservatively via floor so sum(V_q) <= 125 and remainder >= 0 goes into central peak bin
    V_q = [Fraction(max(0, int(math.floor(float(v) * 100))), 100) for v in V_bins]
    target_sum = Fraction(m_sub) * Fraction(5, 1)
    rem = target_sum - sum(V_q)
    assert rem >= 0, f"Unexpected negative remainder {rem}"
    V_q[m_sub // 2] += rem

    certs = {
        "random_dimer_qi": {
            "N": N_rd,
            "dx": frac_pair(dx_rd),
            "E": frac_pair(E_rd),
            "cos_theta": frac_pair(cosT),
            "sin_theta": frac_pair(sinT),
            "V": [frac_pair(v) for v in V_rd],
            "psi_re": [frac_pair(v) for v in psi_re],
            "psi_im": [frac_pair(v) for v in psi_im],
            "A_re": frac_pair(A_rd[0]),
            "A_im": frac_pair(A_rd[1]),
            "B_re": frac_pair(B_rd[0]),
            "B_im": frac_pair(B_rd[1]),
        },
        "cayley_step_qi": {
            "N": N_cn,
            "t": frac_pair(t_cn),
            "dt": frac_pair(dt_cn),
            "V": [frac_pair(v) for v in V_cn],
            "psi0_re": [frac_pair(z[0]) for z in psi0_cn],
            "psi0_im": [frac_pair(z[1]) for z in psi0_cn],
            "psi1_re": [frac_pair(z[0]) for z in psi1_cn],
            "psi1_im": [frac_pair(z[1]) for z in psi1_cn],
        },
        "pt_unbroken_qi": pt_cert,
        "peierls_2d_qi": peierls_cert,
        "broadband_wkb": {
            "energies": [[17, 20], [1, 1], [23, 20]],
            "dx": [3, 25],
            "Vbar": [5, 1],
            "V": [frac_pair(v) for v in V_q],
        },
    }
    return certs


def run_pillar5(out_dir: str = "/root/qm_project/phase3_results"):
    os.makedirs(out_dir, exist_ok=True)
    emission = run_field_emission_curves()
    out_path = os.path.join(out_dir, "pillar5_field_emission.json")
    with open(out_path, "w") as f:
        json.dump(emission, f, indent=2)
    print(f"[Pillar 5] Saved {out_path}")
    for s in emission["J_curves"]:
        print(f"  {s:18s} | J(F=0.45)={emission['J_curves'][s][0]:.3e} | J(F=2.40)={emission['J_curves'][s][-1]:.4f}")

    broadband_path = os.path.join(out_dir, "pillar2_broadband.json")
    if os.path.exists(broadband_path):
        certs = build_phase3_lean_certificates(broadband_path)
        cert_path = os.path.join(out_dir, "lean_phase3_certificates.json")
        with open(cert_path, "w") as f:
            json.dump(certs, f, indent=2)
        print(f"[Pillar 5] Saved exact Q/Q[i] Lean 4 certificates to {cert_path}")
        print(f"  Random-Dimer B = ({certs['random_dimer_qi']['B_re']}, {certs['random_dimer_qi']['B_im']}) (expect 0!)")
    return emission


if __name__ == "__main__":
    run_pillar5()
