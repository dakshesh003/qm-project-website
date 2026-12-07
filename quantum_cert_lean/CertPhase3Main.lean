import QuantumCert

open QuantumCert

def randomDimerCert0 : ScatteringQiCert where
  N := 10
  dx := (1 : ℚ) / 2
  E := (8 : ℚ) / 5
  cosT := (3 : ℚ) / 5
  sinT := (4 : ℚ) / 5
  V := #[(0 : ℚ) / 1, (0 : ℚ) / 1, (-(12 : ℚ) / 5), (-(12 : ℚ) / 5), (0 : ℚ) / 1, (0 : ℚ) / 1, (-(12 : ℚ) / 5), (-(12 : ℚ) / 5), (0 : ℚ) / 1, (0 : ℚ) / 1]
  psiRe := #[(-(237 : ℚ) / 3125), (-(527 : ℚ) / 625), (-(117 : ℚ) / 125), (527 : ℚ) / 625, (117 : ℚ) / 125, (7 : ℚ) / 25, (-(3 : ℚ) / 5), (-(7 : ℚ) / 25), (3 : ℚ) / 5, (1 : ℚ) / 1]
  psiIm := #[(3116 : ℚ) / 3125, (336 : ℚ) / 625, (-(44 : ℚ) / 125), (-(336 : ℚ) / 625), (44 : ℚ) / 125, (24 : ℚ) / 25, (4 : ℚ) / 5, (-(24 : ℚ) / 25), (-(4 : ℚ) / 5), (0 : ℚ) / 1]
  ARe := (-(237 : ℚ) / 3125)
  AIm := (3116 : ℚ) / 3125
  BRe := (0 : ℚ) / 1
  BIm := (0 : ℚ) / 1

def cayleyStepCert0 : CayleyStepCert where
  N := 6
  t := (1 : ℚ) / 2
  dt := (1 : ℚ) / 2
  V := #[(1 : ℚ) / 1, (0 : ℚ) / 1, (3 : ℚ) / 2, (2 : ℚ) / 1, (1 : ℚ) / 2, (1 : ℚ) / 1]
  psi0Re := #[(1 : ℚ) / 1, (0 : ℚ) / 1, (-(1 : ℚ) / 2), (1 : ℚ) / 3, (0 : ℚ) / 1, (1 : ℚ) / 2]
  psi0Im := #[(0 : ℚ) / 1, (1 : ℚ) / 1, (1 : ℚ) / 2, (-(1 : ℚ) / 4), (1 : ℚ) / 2, (0 : ℚ) / 1]
  psi1Re := #[(127939547691 : ℚ) / 305349650105, (390348454384 : ℚ) / 916048950315, (72215048209 : ℚ) / 610699300210, (-(19551627267 : ℚ) / 61069930021), (410510186864 : ℚ) / 916048950315, (140413619727 : ℚ) / 610699300210]
  psi1Im := #[(-(601140239896 : ℚ) / 916048950315), (937232548037 : ℚ) / 916048950315, (484594084247 : ℚ) / 610699300210, (-(184374106321 : ℚ) / 732839160252), (778346346629 : ℚ) / 1832097900630, (-(283008679016 : ℚ) / 916048950315)]

def ptUnbrokenCert0 : PTUnbrokenCert where
  N := 3
  t := (1 : ℚ) / 1
  VRe := #[(0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1]
  VIm := #[(-(1 : ℚ) / 1), (0 : ℚ) / 1, (1 : ℚ) / 1]
  lamRe := (3 : ℚ) / 1
  psiRe := #[(1 : ℚ) / 1, (-(1 : ℚ) / 1), (0 : ℚ) / 1]
  psiIm := #[(0 : ℚ) / 1, (-(1 : ℚ) / 1), (1 : ℚ) / 1]
  uRe := (0 : ℚ) / 1
  uIm := (-(1 : ℚ) / 1)

def peierlsCert0 : Peierls2DCert where
  t := (1 : ℚ) / 1
  cosPhi := (3 : ℚ) / 5
  sinPhi := (4 : ℚ) / 5

def broadbandWkbCert0 : BroadbandWkbCert where
  energies := #[(17 : ℚ) / 20, (1 : ℚ) / 1, (23 : ℚ) / 20]
  dx := (3 : ℚ) / 25
  Vbar := (5 : ℚ) / 1
  V := #[(7 : ℚ) / 2, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (281 : ℚ) / 25, (2388 : ℚ) / 25, (281 : ℚ) / 25, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (0 : ℚ) / 1, (7 : ℚ) / 2]

def main : IO Unit := do
  let mut allOk := true
  let ok_rd := verifyScatteringQiCertB randomDimerCert0
  IO.println s!"[RandomDimerQiCert] exact T=1, R=0 (N={randomDimerCert0.N}): {ok_rd}"
  if !ok_rd then allOk := false
  if randomDimerCert0.BRe != 0 || randomDimerCert0.BIm != 0 then
    IO.println "[FAIL] Expected B=0 for resonant dimer!"
    allOk := false
  let ok_cn := verifyCayleyStepCertB cayleyStepCert0
  IO.println s!"[CayleyStepCert] exact Q[i] TDSE step (N={cayleyStepCert0.N}): {ok_cn}"
  if !ok_cn then allOk := false
  let ok_pt := verifyPTUnbrokenCertB ptUnbrokenCert0
  IO.println s!"[PTUnbrokenCert] exact Q[i] PT eigenpair (N={ptUnbrokenCert0.N}): {ok_pt}"
  if !ok_pt then allOk := false
  let ok_p2 := verifyPeierls2DCertB peierlsCert0
  IO.println s!"[Peierls2DCert] exact Q[i] AB plaquette Hermiticity: {ok_p2}"
  if !ok_p2 then allOk := false
  let ok_bw := verifyBroadbandWkbCertB broadbandWkbCert0
  IO.println s!"[BroadbandWkbCert] uniform ceiling across {broadbandWkbCert0.energies.size} energies: {ok_bw}"
  if !ok_bw then allOk := false
  if !allOk then
    throw (IO.userError "One or more Phase 3 certificates failed!")
  IO.println "[+] ALL PHASE 3 QUANTUMCERT RATIONAL WITNESSES VERIFIED."
