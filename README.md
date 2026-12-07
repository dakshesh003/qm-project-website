# Computational Quantum Transport & Lean 4 Verification (`QuantumCert`)

A computational quantum mechanics and formal-verification project by **Dakshesh Das** (`dakshesh236@gmail.com`).

- **Live Project Site:** https://dakshesh003.github.io/qm-project-website/
- **Lean 4 Verification (`QuantumCert`):** [`quantum_cert_lean/`](https://github.com/dakshesh003/qm-project-website/tree/main/quantum_cert_lean) (mirrored in full in this public repository)

---

## Repository Index

| Directory | Contents | Key Manuscript / Entrypoint |
|---|---|---|
| [`phase1/`](phase1/) | Dependency-free pure Python Schrödinger solver (Sturm bisection + inverse iteration), geometric barrier shape-factor study, double-well, Morse, periodic bands, scattering, and TDSE | [`phase1/main.pdf`](phase1/main.pdf), [`phase1/verify_pure_python.py`](phase1/verify_pure_python.py) |
| [`phase2/`](phase2/) | Disordered resonance anomalies (`#9634`, `#4727`), variational equal-area WKB bounds, $\mathcal{PT}$-symmetry exceptional points, and initial Lean 4 verification | [`phase2/main_phase2.pdf`](phase2/main_phase2.pdf), [`phase2/phase2_research.py`](phase2/phase2_research.py) |
| [`phase3/`](phase3/) | **Audited & Corrected Phase 3**: AAH transition & random-dimer delocalization vs.\ Fibonacci Cantor-gap/critical regimes (Redheffer S-matrix), wide-domain broadband inverse design ($W=3.00$), Floquet CDT & PAT ($[-80,80]$), 2D Strang–Cayley + Peierls AB ring + fragility controls, and 3D planar Murphy–Good field emission | [`phase3/main_phase3.pdf`](phase3/main_phase3.pdf), [`phase3/run_phase3.py`](phase3/run_phase3.py) |
| [`quantum_cert_lean/`](quantum_cert_lean/) | Lean 4 (`v4.36.0` + Mathlib) `QuantumCert` library (11 modules, 2,279 non-empty custom LOC, 38 definitions, 80 theorems/lemmas, 38 axiom-audited theorems, 9 exact $\mathbb{Q}/\mathbb{Q}[i]$ witnesses) | [`quantum_cert_lean/CertPhase3Main.lean`](quantum_cert_lean/CertPhase3Main.lean), [`quantum_cert_lean/scripts/audit_quantumcert.lean`](quantum_cert_lean/scripts/audit_quantumcert.lean) |

Root website assets (`index.html`, `dashboard.html`, `main.pdf`, `figures/`) serve the GitHub Pages showcase.

---

## Phase 3 Audit Fixes & Reproducibility

Following an independent anomaly audit, the Phase 3 codebase and manuscript (`phase3/main_phase3.pdf`) incorporate these verified corrections:

1. **Pillar 2 Wide-Domain TDSE & Exact Width (`W = 3.00`):** Expanded TDSE domain to `[-70, 70]` with launch `x0 = -24.0` (eliminating the $2{,}100\times$ tail-overlap/wall-reflection artifact at $\sigma = 4.0$: `1.479e-7` vs.\ exact $k$-integral `1.470e-7`), fixed the `151`-point `W = 3.02` fencepost error via a 150-cell grid (`W = 3.00`), evaluated the WKB ceiling at $E_{\min} = 0.85$ ($\gamma \le 8.6429$), and generated a non-trivial 25-bin quantized `BroadbandWkbCert`.
2. **Pillar 1 Critical vs. Gap & Redheffer S-Matrix:** Replaced float64 transfer-matrix overflow with an unconditionally stable Redheffer star-product S-matrix (`|T + R - 1| <= 1.50e-12`), separated Anderson arithmetic mean $\langle T \rangle = 1.345 \times 10^{-4}$ from log-normal typical $T_{\mathrm{typ}} = 4.112 \times 10^{-10}$, and contrasted Fibonacci Cantor-gap decay ($E = 3.0$, $T = 2.860 \times 10^{-48}$) against critical-state transmission ($E = 2.4$, $T = 0.7467$).
3. **Pillar 3 PAT Domain & CDT Multi-Level Shift:** Expanded PAT domain to `[-80, 80]` (boundary density $\le 8.97 \times 10^{-14}$) and documented the cosine drive $F_0 x \cos(\omega t)$ and multi-level shift ($u = 2.20$ vs.\ $2.405$).
4. **Pillar 4 2D Control & AB Fragility:** Added explicit 2D potential equations, a $y$-uniform on-axis thinning control ($P_T = 0.7713$ vs.\ $0.2520$ nozzle and $0.0613$ slab, refuting naive quantum funnel focusing), exact matched semi-infinite lead self-energy formulas $\Sigma_{L,R}$, and 1-site/disorder AB ring fragility checks.
5. **Pillar 5 3D Murphy–Good Scaling:** Adopted the consistent 3D planar supply function $N_{\mathrm{3D}}(E_x) = \frac{k_B T}{2\pi^2} \ln(1 + e^{(E_F - E_x)/k_B T})$ with $\ln(J_{\mathrm{3D}}/F^2)$ vs.\ $1/F$ (alongside 1D Landauer $J_{\mathrm{1D}}$ scaling as $F^1 e^{-b/F}$), and explicitly documented the $V=0$ flat-collector ramp truncation and $E_{\max} = 2.50$ integration bound.

---

## Quick Start

```bash
# Run Phase 1 dependency-free solver
python3 phase1/verify_pure_python.py

# Regenerate Phase 3 data and figures (requires NumPy + Matplotlib)
PYTHONPATH=phase3 python3 phase3/run_phase3.py
python3 phase3/generate_phase3_figures.py
```
