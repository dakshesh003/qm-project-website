#!/usr/bin/env python3
"""Generate CertPhase3Main.lean and update scripts/audit_quantumcert.lean from Phase 3 certs."""

import json
import os


def fmt_rat(pair):
    n, d = pair
    if n < 0:
        return f"(-({-n} : ℚ) / {d})"
    return f"({n} : ℚ) / {d}"


def fmt_rat_array(arr):
    return "#[" + ", ".join(fmt_rat(p) for p in arr) + "]"


def main():
    with open("/root/qm_project/phase3_results/lean_phase3_certificates.json") as f:
        certs = json.load(f)

    rd = certs["random_dimer_qi"]
    cn = certs["cayley_step_qi"]
    pt = certs["pt_unbroken_qi"]
    p2 = certs["peierls_2d_qi"]
    bw = certs["broadband_wkb"]

    lines = [
        "import QuantumCert",
        "",
        "open QuantumCert",
        "",
        "def randomDimerCert0 : ScatteringQiCert where",
        f'  N := {rd["N"]}',
        f'  dx := {fmt_rat(rd["dx"])}',
        f'  E := {fmt_rat(rd["E"])}',
        f'  cosT := {fmt_rat(rd["cos_theta"])}',
        f'  sinT := {fmt_rat(rd["sin_theta"])}',
        f'  V := {fmt_rat_array(rd["V"])}',
        f'  psiRe := {fmt_rat_array(rd["psi_re"])}',
        f'  psiIm := {fmt_rat_array(rd["psi_im"])}',
        f'  ARe := {fmt_rat(rd["A_re"])}',
        f'  AIm := {fmt_rat(rd["A_im"])}',
        f'  BRe := {fmt_rat(rd["B_re"])}',
        f'  BIm := {fmt_rat(rd["B_im"])}',
        "",
        "def cayleyStepCert0 : CayleyStepCert where",
        f'  N := {cn["N"]}',
        f'  t := {fmt_rat(cn["t"])}',
        f'  dt := {fmt_rat(cn["dt"])}',
        f'  V := {fmt_rat_array(cn["V"])}',
        f'  psi0Re := {fmt_rat_array(cn["psi0_re"])}',
        f'  psi0Im := {fmt_rat_array(cn["psi0_im"])}',
        f'  psi1Re := {fmt_rat_array(cn["psi1_re"])}',
        f'  psi1Im := {fmt_rat_array(cn["psi1_im"])}',
        "",
        "def ptUnbrokenCert0 : PTUnbrokenCert where",
        f'  N := {pt["N"]}',
        f'  t := {fmt_rat(pt["t"])}',
        f'  VRe := {fmt_rat_array(pt["V_re"])}',
        f'  VIm := {fmt_rat_array(pt["V_im"])}',
        f'  lamRe := {fmt_rat(pt["lam_re"])}',
        f'  psiRe := {fmt_rat_array(pt["psi_re"])}',
        f'  psiIm := {fmt_rat_array(pt["psi_im"])}',
        f'  uRe := {fmt_rat(pt["u_re"])}',
        f'  uIm := {fmt_rat(pt["u_im"])}',
        "",
        "def peierlsCert0 : Peierls2DCert where",
        f'  t := {fmt_rat(p2["t_re"])}',
        f'  cosPhi := {fmt_rat(p2["cos_phi"])}',
        f'  sinPhi := {fmt_rat(p2["sin_phi"])}',
        "",
        "def broadbandWkbCert0 : BroadbandWkbCert where",
        f'  energies := {fmt_rat_array(bw["energies"])}',
        f'  dx := {fmt_rat(bw["dx"])}',
        f'  Vbar := {fmt_rat(bw["Vbar"])}',
        f'  V := {fmt_rat_array(bw["V"])}',
        "",
        "def main : IO Unit := do",
        "  let mut allOk := true",
        "  let ok_rd := verifyScatteringQiCertB randomDimerCert0",
        '  IO.println s!"[RandomDimerQiCert] exact T=1, R=0 (N={randomDimerCert0.N}): {ok_rd}"',
        "  if !ok_rd then allOk := false",
        "  if randomDimerCert0.BRe != 0 || randomDimerCert0.BIm != 0 then",
        '    IO.println "[FAIL] Expected B=0 for resonant dimer!"',
        "    allOk := false",
        "  let ok_cn := verifyCayleyStepCertB cayleyStepCert0",
        '  IO.println s!"[CayleyStepCert] exact Q[i] TDSE step (N={cayleyStepCert0.N}): {ok_cn}"',
        "  if !ok_cn then allOk := false",
        "  let ok_pt := verifyPTUnbrokenCertB ptUnbrokenCert0",
        '  IO.println s!"[PTUnbrokenCert] exact Q[i] PT eigenpair (N={ptUnbrokenCert0.N}): {ok_pt}"',
        "  if !ok_pt then allOk := false",
        "  let ok_p2 := verifyPeierls2DCertB peierlsCert0",
        '  IO.println s!"[Peierls2DCert] exact Q[i] AB plaquette Hermiticity: {ok_p2}"',
        "  if !ok_p2 then allOk := false",
        "  let ok_bw := verifyBroadbandWkbCertB broadbandWkbCert0",
        '  IO.println s!"[BroadbandWkbCert] uniform ceiling across {broadbandWkbCert0.energies.size} energies: {ok_bw}"',
        "  if !ok_bw then allOk := false",
        "  if !allOk then",
        '    throw (IO.userError "One or more Phase 3 certificates failed!")',
        '  IO.println "[+] ALL PHASE 3 QUANTUMCERT RATIONAL WITNESSES VERIFIED."',
    ]

    with open("/root/qm_project/lean_src/CertPhase3Main.lean", "w") as f:
        f.write("\n".join(lines) + "\n")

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
#print axioms QuantumCert.crankNicolson_chain_preserves_norm
#print axioms QuantumCert.verifySpectralCertB_sound
#print axioms QuantumCert.verifyWkbBarrierCertB_sound
#print axioms QuantumCert.verifyScatteringQiCertB_sound
#print axioms QuantumCert.det_transferStep
#print axioms QuantumCert.det_transferChain
#print axioms QuantumCert.dimer_square_neg_one
#print axioms QuantumCert.dimer_pair_mulVec_neg
#print axioms QuantumCert.transferChain_dimer_insert
#print axioms QuantumCert.pt_pseudo_unitarity_sq
#print axioms QuantumCert.peierlsHamiltonian_isHermitian
#print axioms QuantumCert.gaugeTransform_preserves_normSq
#print axioms QuantumCert.peierls_gauge_expectation_invariant
#print axioms QuantumCert.verifyCayleyStepCertB_sound
#print axioms QuantumCert.verifyBroadbandWkbCertB_sound
#print axioms QuantumCert.verifyPeierls2DCertB_sound
#print axioms QuantumCert.verifyPTUnbrokenCertB_sound
"""
    with open("/root/qm_project/lean_src/scripts/audit_quantumcert.lean", "w") as f:
        f.write(audit)
    print("[+] Generated CertPhase3Main.lean and updated scripts/audit_quantumcert.lean (38 audited theorems)")


if __name__ == "__main__":
    main()
