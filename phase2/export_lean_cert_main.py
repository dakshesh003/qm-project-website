#!/usr/bin/env python3
"""Generate CertMain.lean and scripts/audit_quantumcert.lean from lean_certificates.json."""

import json
import os

with open("/root/qm_project/phase2_results/lean_certificates.json") as f:
    certs = json.load(f)


def fmt_rat(pair):
    n, d = pair
    if n < 0:
        return f"(-({-n} : ℚ) / {d})"
    return f"({n} : ℚ) / {d}"


def fmt_rat_array(arr):
    return "#[" + ", ".join(fmt_rat(p) for p in arr) + "]"


lines = [
    "import QuantumCert",
    "",
    "open QuantumCert",
    "",
]

spec_names = []
for idx, sw in enumerate(certs["spectral_witnesses"]):
    cname = f"specCert{idx}"
    spec_names.append(cname)
    lines += [
        f"def {cname} : SpectralCert where",
        f'  name := "{sw["name"]}"',
        f'  N := {sw["N"]}',
        f'  t := {fmt_rat(sw["t"])}',
        f'  V := {fmt_rat_array(sw["V"])}',
        f'  mu := {fmt_rat(sw["mu"])}',
        f'  psi := {fmt_rat_array(sw["psi"])}',
        f'  eps := {fmt_rat(sw["eps"])}',
        "",
    ]

sc = certs["scattering_exact_qi"]
lines += [
    "def scatterCert0 : ScatteringQiCert where",
    f'  N := {sc["N"]}',
    f'  dx := {fmt_rat(sc["dx"])}',
    f'  E := {fmt_rat(sc["E"])}',
    f'  cosT := {fmt_rat(sc["cos_theta"])}',
    f'  sinT := {fmt_rat(sc["sin_theta"])}',
    f'  V := {fmt_rat_array(sc["V"])}',
    f'  psiRe := {fmt_rat_array(sc["psi_re"])}',
    f'  psiIm := {fmt_rat_array(sc["psi_im"])}',
    f'  ARe := {fmt_rat(sc["A_re"])}',
    f'  AIm := {fmt_rat(sc["A_im"])}',
    f'  BRe := {fmt_rat(sc["B_re"])}',
    f'  BIm := {fmt_rat(sc["B_im"])}',
    "",
]

wk = certs["wkb_witness"]
lines += [
    "def wkbCert0 : WkbBarrierCert where",
    f'  E := {fmt_rat(wk["E"])}',
    f'  dx := {fmt_rat(wk["dx"])}',
    f'  Vbar := {fmt_rat(wk["Vbar"])}',
    f'  V := {fmt_rat_array(wk["V"])}',
    "",
    "def main : IO Unit := do",
    "  let mut allOk := true",
]

for cname in spec_names:
    lines += [
        f"  let ok_{cname} := verifySpectralCertB {cname}",
        f'  IO.println s!"[SpectralCert] {{{cname}.name}} (N={{{cname}.N}}): {{ok_{cname}}}"',
        f"  if !ok_{cname} then allOk := false",
    ]

lines += [
    "  let ok_sc := verifyScatteringQiCertB scatterCert0",
    '  IO.println s!"[ScatteringQiCert] exact Q[i] unitarity (N={scatterCert0.N}): {ok_sc}"',
    "  if !ok_sc then allOk := false",
    "  let ok_wkb := verifyWkbBarrierCertB wkbCert0",
    '  IO.println s!"[WkbBarrierCert] area-normalized ceiling (m={wkbCert0.V.size}): {ok_wkb}"',
    "  if !ok_wkb then allOk := false",
    "  if !allOk then",
    '    throw (IO.userError "One or more certificates failed verification!")',
    '  IO.println "[+] ALL QUANTUMCERT RATIONAL WITNESSES VERIFIED."',
]

with open("/root/qm_project/lean_src/CertMain.lean", "w") as f:
    f.write("\n".join(lines) + "\n")

os.makedirs("/root/qm_project/lean_src/scripts", exist_ok=True)
audit = """import QuantumCert

#print axioms QuantumCert.schrodingerMatrix_isHermitian
#print axioms QuantumCert.rayleigh_quotient_eq
#print axioms QuantumCert.schrodingerMatrix_posDef
#print axioms QuantumCert.krylov_bogoliubov_bound
#print axioms QuantumCert.schrodinger_gershgorin_bounds
#print axioms QuantumCert.sturm_no_consecutive_zeros
#print axioms QuantumCert.sturm_opposite_signs_at_root
#print axioms QuantumCert.sturmPoly_pos_neg_infty
#print axioms QuantumCert.sturmPoly_alt_pos_infty
#print axioms QuantumCert.sturm_bracket_has_root
#print axioms QuantumCert.discreteWronskian_complex_step
#print axioms QuantumCert.discreteWronskian_real_step
#print axioms QuantumCert.discreteWronskian_grid_invariant
#print axioms QuantumCert.scattering_unitarity_from_wronskian
#print axioms QuantumCert.schrodingerMatrixℂ_comm_ptOp
#print axioms QuantumCert.pt_conjugate_eigenpair
#print axioms QuantumCert.pt_unbroken_eigenvalue_real
#print axioms QuantumCert.uniform_maximizes_gamowDisc
#print axioms QuantumCert.uniform_strictly_maximizes_gamowDisc
#print axioms QuantumCert.crankNicolson_lhs_isUnit
#print axioms QuantumCert.crankNicolson_preserves_norm
#print axioms QuantumCert.verifySpectralCertB_sound
#print axioms QuantumCert.verifyWkbBarrierCertB_sound
"""
with open("/root/qm_project/lean_src/scripts/audit_quantumcert.lean", "w") as f:
    f.write(audit)

print("[+] Generated CertMain.lean and scripts/audit_quantumcert.lean")
