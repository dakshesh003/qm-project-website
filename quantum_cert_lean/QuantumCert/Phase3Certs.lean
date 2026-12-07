import QuantumCert.CertVerifier
import QuantumCert.CayleyUnitarity
import QuantumCert.PTSymmetrySpectral
import QuantumCert.PeierlsGauge2D
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Phase 3 Proof-Carrying Rational Certificates & Soundness Bridges
Extends `CertVerifier.lean` with machine-checked soundness bridges for:
1. `verifyScatteringQiCertB_sound`: exact `ℚ[i]` discrete scattering unitarity `|B/A|² + 1/|A|² = 1`.
2. `CayleyStepCert`: exact `ℚ[i]` Crank–Nicolson TDSE step soundness (`normSqℂ ψ₁ = normSqℂ ψ₀`).
3. `PTUnbrokenCert`: exact `ℚ[i]` PT-symmetric Hamiltonian + unbroken eigenpair (`lam.im = 0`).
4. `BroadbandWkbCert`: uniform WKB ceiling across an arbitrary passband energy array.
5. `Peierls2DCert`: exact `ℚ[i]` 4-site Peierls plaquette Hermiticity.
-/

namespace QuantumCert

open Matrix Finset

/-- **Soundness Theorem for `verifyScatteringQiCertB`**:
    Whenever `verifyScatteringQiCertB c = true`, the exact rational amplitudes `A, B : ℂ`
    satisfy `A ≠ 0` and exact scattering unitarity `|B / A|² + 1 / |A|² = 1`. -/
theorem verifyScatteringQiCertB_sound (c : ScatteringQiCert)
    (hok : verifyScatteringQiCertB c = true) :
    let A : ℂ := ⟨(c.ARe : ℝ), (c.AIm : ℝ)⟩
    let B : ℂ := ⟨(c.BRe : ℝ), (c.BIm : ℝ)⟩
    A ≠ 0 ∧ absSq (B / A) + 1 / absSq A = 1 := by
  intro A B
  unfold verifyScatteringQiCertB at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  have hunit : c.ARe ^ 2 + c.AIm ^ 2 - (c.BRe ^ 2 + c.BIm ^ 2) = 1 := hok.2
  have hdiff : absSq A - absSq B = 1 := by
    unfold absSq
    dsimp [A, B]
    exact_mod_cast hunit
  have hbal : (absSq A - absSq B) * Real.sin (Real.pi / 2) = absSq (1 : ℂ) * Real.sin (Real.pi / 2) := by
    have h1 : absSq (1 : ℂ) = 1 := by unfold absSq; simp
    rw [hdiff, h1]
  exact scattering_unitarity_from_wronskian A B 1 (Real.pi / 2)
    (by simp [Real.sin_pi_div_two]) (by unfold absSq; simp) hbal

/-- Exact `ℚ[i]` Crank–Nicolson time step witness for real diagonal potential `V` and hopping `t`. -/
structure CayleyStepCert where
  N : Nat
  t : ℚ
  dt : ℚ
  V : Array ℚ
  psi0Re : Array ℚ
  psi0Im : Array ℚ
  psi1Re : Array ℚ
  psi1Im : Array ℚ
  deriving Repr

def verifyCayleyStepCertB (c : CayleyStepCert) : Bool :=
  let sizeOk :=
    (c.N > 0) && (c.V.size == c.N) &&
    (c.psi0Re.size == c.N) && (c.psi0Im.size == c.N) &&
    (c.psi1Re.size == c.N) && (c.psi1Im.size == c.N)
  let alpha := c.dt / 2
  let eqOk :=
    (List.range c.N).all fun i =>
      let h0Re := schrodingerMulVecQ c.N c.V c.t c.psi0Re i
      let h0Im := schrodingerMulVecQ c.N c.V c.t c.psi0Im i
      let h1Re := schrodingerMulVecQ c.N c.V c.t c.psi1Re i
      let h1Im := schrodingerMulVecQ c.N c.V c.t c.psi1Im i
      let lhsRe := getQ c.psi1Re i - alpha * h1Im
      let lhsIm := getQ c.psi1Im i + alpha * h1Re
      let rhsRe := getQ c.psi0Re i + alpha * h0Im
      let rhsIm := getQ c.psi0Im i - alpha * h0Re
      (lhsRe == rhsRe) && (lhsIm == rhsIm)
  sizeOk && eqOk

private theorem schrodingerMulVecℂ_eq {N : Nat} (V : Array ℚ) (t : ℚ)
    (vRe vIm : Array ℚ) (i : Fin N) :
    let V_c : Fin N → ℂ := fun k => ((getQ V k.1 : ℝ) : ℂ)
    let v_c : Fin N → ℂ := fun k => ⟨(getQ vRe k.1 : ℝ), (getQ vIm k.1 : ℝ)⟩
    (schrodingerMatrixℂ N V_c (t : ℝ) *ᵥ v_c) i =
      ⟨(schrodingerMulVecQ N V t vRe i.1 : ℝ), (schrodingerMulVecQ N V t vIm i.1 : ℝ)⟩ := by
  intro V_c v_c
  simp only [mulVec, dotProduct, schrodingerMatrixℂ, Matrix.of_apply]
  -- Expand sum over Fin N into diagonal, i+1, i-1 terms
  have hsum : (∑ j : Fin N,
      ((if i = j then ((2 * (t : ℝ) : ℝ) : ℂ) + V_c i else 0)
      - (if (i : ℕ) + 1 = (j : ℕ) then ((t : ℝ) : ℂ) else 0)
      - (if (j : ℕ) + 1 = (i : ℕ) then ((t : ℝ) : ℂ) else 0)) * v_c j) =
      (((2 * (t : ℝ) : ℝ) : ℂ) + V_c i) * v_c i
      - (if h : (i : ℕ) + 1 < N then ((t : ℝ) : ℂ) * v_c ⟨i.1 + 1, h⟩ else 0)
      - (if h : 0 < (i : ℕ) then ((t : ℝ) : ℂ) * v_c ⟨i.1 - 1, by omega⟩ else 0) := by
    have hsplit : (∑ j : Fin N,
        ((if i = j then ((2 * (t : ℝ) : ℝ) : ℂ) + V_c i else 0)
        - (if (i : ℕ) + 1 = (j : ℕ) then ((t : ℝ) : ℂ) else 0)
        - (if (j : ℕ) + 1 = (i : ℕ) then ((t : ℝ) : ℂ) else 0)) * v_c j) =
        (∑ j : Fin N, if i = j then (((2 * (t : ℝ) : ℝ) : ℂ) + V_c i) * v_c j else 0)
        - (∑ j : Fin N, if (i : ℕ) + 1 = (j : ℕ) then ((t : ℝ) : ℂ) * v_c j else 0)
        - (∑ j : Fin N, if (j : ℕ) + 1 = (i : ℕ) then ((t : ℝ) : ℂ) * v_c j else 0) := by
      simp only [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [hsplit]
    have s1 : (∑ j : Fin N, if i = j then (((2 * (t : ℝ) : ℝ) : ℂ) + V_c i) * v_c j else 0) =
        (((2 * (t : ℝ) : ℝ) : ℂ) + V_c i) * v_c i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj.symm]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    have s2 : (∑ j : Fin N, if (i : ℕ) + 1 = (j : ℕ) then ((t : ℝ) : ℂ) * v_c j else 0) =
        if h : (i : ℕ) + 1 < N then ((t : ℝ) : ℂ) * v_c ⟨i.1 + 1, h⟩ else 0 := by
      by_cases h : (i : ℕ) + 1 < N
      · simp only [h, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨i.1 + 1, h⟩]
        · simp
        · intro j _ hj
          split_ifs with hij
          · exact False.elim (hj (Fin.ext hij.symm))
          · rfl
        · intro hn; exact absurd (Finset.mem_univ _) hn
      · simp only [h, ↓reduceDIte]
        rw [Finset.sum_eq_zero]
        intro j _; split_ifs with hj
        · exact False.elim (h (hj ▸ j.isLt))
        · rfl
    have s3 : (∑ j : Fin N, if (j : ℕ) + 1 = (i : ℕ) then ((t : ℝ) : ℂ) * v_c j else 0) =
        if h : 0 < (i : ℕ) then ((t : ℝ) : ℂ) * v_c ⟨i.1 - 1, by omega⟩ else 0 := by
      by_cases h : 0 < (i : ℕ)
      · simp only [h, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
        · have heq : i.1 - 1 + 1 = i.1 := by omega
          simp [heq]
        · intro j _ hj
          split_ifs with hji
          · exact False.elim (hj (Fin.ext (by dsimp; omega)))
          · rfl
        · intro hn; exact absurd (Finset.mem_univ _) hn
      · simp only [h, ↓reduceDIte]
        rw [Finset.sum_eq_zero]
        intro j _; split_ifs with hj
        · omega
        · rfl
    rw [s1, s2, s3]
  rw [hsum]
  unfold schrodingerMulVecQ
  dsimp [V_c, v_c]
  apply Complex.ext
  · split_ifs <;> simp
  · split_ifs <;> simp

private theorem schrodingerMatrixℂ_real_isHermitian (N : Nat) (V : Fin N → ℝ) (t : ℝ) :
    (schrodingerMatrixℂ N (fun i => (V i : ℂ)) t).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  simp only [Matrix.conjTranspose_apply, schrodingerMatrixℂ, Matrix.of_apply, star_sub]
  by_cases h1 : i = j
  · subst h1
    split_ifs <;> simp
  · have h1' : j ≠ i := Ne.symm h1
    simp only [h1, h1', ↓reduceIte]
    split_ifs <;> simp

/-- **Soundness Theorem for `verifyCayleyStepCertB`**:
    Whenever `verifyCayleyStepCertB c = true`, the exact rational Crank–Nicolson step
    preserves `ℓ²`-norm: `normSqℂ ψ₁ = normSqℂ ψ₀`. -/
theorem verifyCayleyStepCertB_sound (c : CayleyStepCert)
    (hok : verifyCayleyStepCertB c = true) :
    let ψ0 : Fin c.N → ℂ := fun i => ⟨(getQ c.psi0Re i.1 : ℝ), (getQ c.psi0Im i.1 : ℝ)⟩
    let ψ1 : Fin c.N → ℂ := fun i => ⟨(getQ c.psi1Re i.1 : ℝ), (getQ c.psi1Im i.1 : ℝ)⟩
    normSqℂ ψ1 = normSqℂ ψ0 := by
  intro ψ0 ψ1
  unfold verifyCayleyStepCertB at hok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hok
  have heq_list := hok.2
  let V_r : Fin c.N → ℝ := fun i => (getQ c.V i.1 : ℝ)
  let H : Matrix (Fin c.N) (Fin c.N) ℂ := schrodingerMatrixℂ c.N (fun i => (V_r i : ℂ)) (c.t : ℝ)
  have hH : H.IsHermitian := schrodingerMatrixℂ_real_isHermitian c.N V_r (c.t : ℝ)
  let α : ℝ := ((c.dt / 2 : ℚ) : ℝ)
  have hstep : (1 + (Complex.I * (α : ℂ)) • H) *ᵥ ψ1 = (1 - (Complex.I * (α : ℂ)) • H) *ᵥ ψ0 := by
    ext i
    have hi := heq_list i.1 i.isLt
    rcases hi with ⟨hre, him⟩
    have h0 : (H *ᵥ ψ0) i = ⟨(schrodingerMulVecQ c.N c.V c.t c.psi0Re i.1 : ℝ),
        (schrodingerMulVecQ c.N c.V c.t c.psi0Im i.1 : ℝ)⟩ :=
      schrodingerMulVecℂ_eq c.V c.t c.psi0Re c.psi0Im i
    have h1 : (H *ᵥ ψ1) i = ⟨(schrodingerMulVecQ c.N c.V c.t c.psi1Re i.1 : ℝ),
        (schrodingerMulVecQ c.N c.V c.t c.psi1Im i.1 : ℝ)⟩ :=
      schrodingerMulVecℂ_eq c.V c.t c.psi1Re c.psi1Im i
    have hre_r : (getQ c.psi1Re i.1 : ℝ) - α * (schrodingerMulVecQ c.N c.V c.t c.psi1Im i.1 : ℝ) =
        (getQ c.psi0Re i.1 : ℝ) + α * (schrodingerMulVecQ c.N c.V c.t c.psi0Im i.1 : ℝ) := by
      dsimp [α]; exact_mod_cast hre
    have him_r : (getQ c.psi1Im i.1 : ℝ) + α * (schrodingerMulVecQ c.N c.V c.t c.psi1Re i.1 : ℝ) =
        (getQ c.psi0Im i.1 : ℝ) - α * (schrodingerMulVecQ c.N c.V c.t c.psi0Re i.1 : ℝ) := by
      dsimp [α]; exact_mod_cast him
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [h0, h1]
    apply Complex.ext
    · simp [ψ0, ψ1]; linarith
    · simp [ψ0, ψ1]; linarith
  exact crankNicolson_preserves_norm hH α ψ0 ψ1 hstep

/-- Exact `ℚ[i]` PT-symmetric Hamiltonian + unbroken eigenpair witness. -/
structure PTUnbrokenCert where
  N : Nat
  t : ℚ
  VRe : Array ℚ
  VIm : Array ℚ
  lamRe : ℚ
  psiRe : Array ℚ
  psiIm : Array ℚ
  uRe : ℚ
  uIm : ℚ
  deriving Repr

def verifyPTUnbrokenCertB (c : PTUnbrokenCert) : Bool :=
  let sizeOk :=
    (c.N > 0) && (c.VRe.size == c.N) && (c.VIm.size == c.N) &&
    (c.psiRe.size == c.N) && (c.psiIm.size == c.N)
  let ptPotOk :=
    (List.range c.N).all fun i =>
      let j := c.N - 1 - i
      (getQ c.VRe j == getQ c.VRe i) && (getQ c.VIm j == -getQ c.VIm i)
  let uNonzero := (c.uRe != 0) || (c.uIm != 0)
  let psiNonzero := (List.range c.N).any fun i => (getQ c.psiRe i != 0) || (getQ c.psiIm i != 0)
  let eigOk :=
    (List.range c.N).all fun i =>
      let hRe := schrodingerMulVecQ c.N c.VRe c.t c.psiRe i - getQ c.VIm i * getQ c.psiIm i
      let hIm := schrodingerMulVecQ c.N c.VRe c.t c.psiIm i + getQ c.VIm i * getQ c.psiRe i
      (hRe == c.lamRe * getQ c.psiRe i) && (hIm == c.lamRe * getQ c.psiIm i)
  let ptPsiOk :=
    (List.range c.N).all fun i =>
      let j := c.N - 1 - i
      let ptRe := getQ c.psiRe j
      let ptIm := -getQ c.psiIm j
      let rhsRe := c.uRe * getQ c.psiRe i - c.uIm * getQ c.psiIm i
      let rhsIm := c.uRe * getQ c.psiIm i + c.uIm * getQ c.psiRe i
      (ptRe == rhsRe) && (ptIm == rhsIm)
  sizeOk && ptPotOk && uNonzero && psiNonzero && eigOk && ptPsiOk

/-- **Soundness Theorem for `verifyPTUnbrokenCertB`**:
    Whenever `verifyPTUnbrokenCertB c = true`, the complex potential `V` is `PT`-symmetric,
    `ψ ≠ 0` is an unbroken simultaneous eigenstate of `H` and `ptOp`, and every eigenvalue
    `lam` with `H *ᵥ ψ = lam • ψ` is strictly real (`lam.im = 0`). -/
theorem verifyPTUnbrokenCertB_sound (c : PTUnbrokenCert)
    (hok : verifyPTUnbrokenCertB c = true) :
    let V : Fin c.N → ℂ := fun i => ⟨(getQ c.VRe i.1 : ℝ), (getQ c.VIm i.1 : ℝ)⟩
    let ψ : Fin c.N → ℂ := fun i => ⟨(getQ c.psiRe i.1 : ℝ), (getQ c.psiIm i.1 : ℝ)⟩
    let u : ℂ := ⟨(c.uRe : ℝ), (c.uIm : ℝ)⟩
    IsPTSymmetricPotential V ∧
      ψ ≠ 0 ∧
      u ≠ 0 ∧
      ptOp ψ = u • ψ ∧
      schrodingerMatrixℂ c.N V (c.t : ℝ) *ᵥ ψ = ((c.lamRe : ℝ) : ℂ) • ψ ∧
      ∀ lam : ℂ, schrodingerMatrixℂ c.N V (c.t : ℝ) *ᵥ ψ = lam • ψ → lam.im = 0 := by
  intro V ψ u
  unfold verifyPTUnbrokenCertB at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
    List.all_eq_true, List.any_eq_true, List.mem_range] at hok
  rcases hok with ⟨⟨⟨⟨⟨_, hptPot⟩, hu⟩, hpsi⟩, heig⟩, hptPsi⟩
  have hPT : IsPTSymmetricPotential V := by
    intro i
    have hi := hptPot i.1 i.isLt
    rcases hi with ⟨hre, him⟩
    have hre_r : (getQ c.VRe (c.N - 1 - i.1) : ℝ) = (getQ c.VRe i.1 : ℝ) := by exact_mod_cast hre
    have him_r : (getQ c.VIm (c.N - 1 - i.1) : ℝ) = -(getQ c.VIm i.1 : ℝ) := by exact_mod_cast him
    apply Complex.ext
    · simp [V, revIdx, hre_r]
    · simp [V, revIdx, him_r]
  have hu_ne : u ≠ 0 := by
    intro h0
    have hre_0 : (c.uRe : ℝ) = 0 := by simpa [u] using congrArg Complex.re h0
    have him_0 : (c.uIm : ℝ) = 0 := by simpa [u] using congrArg Complex.im h0
    rcases hu with hre | him
    · exact hre (by exact_mod_cast hre_0)
    · exact him (by exact_mod_cast him_0)
  have hpsi_ne : ψ ≠ 0 := by
    intro h0
    rcases hpsi with ⟨i, hi_lt, hcomp⟩
    have hzi : ψ ⟨i, hi_lt⟩ = 0 := congrFun h0 ⟨i, hi_lt⟩
    have hre_0 : (getQ c.psiRe i : ℝ) = 0 := by simpa [ψ] using congrArg Complex.re hzi
    have him_0 : (getQ c.psiIm i : ℝ) = 0 := by simpa [ψ] using congrArg Complex.im hzi
    rcases hcomp with hre | him
    · exact hre (by exact_mod_cast hre_0)
    · exact him (by exact_mod_cast him_0)
  have hpt_eq : ptOp ψ = u • ψ := by
    ext i
    have hi := hptPsi i.1 i.isLt
    rcases hi with ⟨hre, him⟩
    have hre_r : (getQ c.psiRe (c.N - 1 - i.1) : ℝ) =
        (c.uRe : ℝ) * (getQ c.psiRe i.1 : ℝ) - (c.uIm : ℝ) * (getQ c.psiIm i.1 : ℝ) := by
      exact_mod_cast hre
    have him_r : -(getQ c.psiIm (c.N - 1 - i.1) : ℝ) =
        (c.uRe : ℝ) * (getQ c.psiIm i.1 : ℝ) + (c.uIm : ℝ) * (getQ c.psiRe i.1 : ℝ) := by
      exact_mod_cast him
    apply Complex.ext
    · simp [ptOp, revIdx, ψ, u, hre_r]
    · simp [ptOp, revIdx, ψ, u, him_r]
  have heig_eq : schrodingerMatrixℂ c.N V (c.t : ℝ) *ᵥ ψ = ((c.lamRe : ℝ) : ℂ) • ψ := by
    ext i
    have hsplit : (schrodingerMatrixℂ c.N V (c.t : ℝ) *ᵥ ψ) i =
        (schrodingerMatrixℂ c.N (fun k => ((getQ c.VRe k.1 : ℝ) : ℂ)) (c.t : ℝ) *ᵥ ψ) i +
          (⟨0, (getQ c.VIm i.1 : ℝ)⟩ : ℂ) * ψ i := by
      simp only [mulVec, dotProduct, schrodingerMatrixℂ, Matrix.of_apply]
      have hterm : ∀ j : Fin c.N,
          (((if i = j then ((2 * (c.t : ℝ) : ℝ) : ℂ) + V i else 0)
            - (if (i : ℕ) + 1 = (j : ℕ) then ((c.t : ℝ) : ℂ) else 0)
            - (if (j : ℕ) + 1 = (i : ℕ) then ((c.t : ℝ) : ℂ) else 0)) * ψ j) =
          (((if i = j then ((2 * (c.t : ℝ) : ℝ) : ℂ) + ((getQ c.VRe i.1 : ℝ) : ℂ) else 0)
            - (if (i : ℕ) + 1 = (j : ℕ) then ((c.t : ℝ) : ℂ) else 0)
            - (if (j : ℕ) + 1 = (i : ℕ) then ((c.t : ℝ) : ℂ) else 0)) * ψ j) +
          (if i = j then (⟨0, (getQ c.VIm i.1 : ℝ)⟩ : ℂ) * ψ j else 0) := by
        intro j
        by_cases hij : i = j
        · subst hij
          have hV : V i = ((getQ c.VRe i.1 : ℝ) : ℂ) + ⟨0, (getQ c.VIm i.1 : ℝ)⟩ := by
            apply Complex.ext <;> simp [V]
          simp only [↓reduceIte, hV]
          ring
        · simp [hij]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj.symm]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    have hre_mul := schrodingerMulVecℂ_eq c.VRe c.t c.psiRe c.psiIm i
    have hi := heig i.1 i.isLt
    rcases hi with ⟨hre, him⟩
    have hre_r : (schrodingerMulVecQ c.N c.VRe c.t c.psiRe i.1 : ℝ) -
        (getQ c.VIm i.1 : ℝ) * (getQ c.psiIm i.1 : ℝ) =
        (c.lamRe : ℝ) * (getQ c.psiRe i.1 : ℝ) := by exact_mod_cast hre
    have him_r : (schrodingerMulVecQ c.N c.VRe c.t c.psiIm i.1 : ℝ) +
        (getQ c.VIm i.1 : ℝ) * (getQ c.psiRe i.1 : ℝ) =
        (c.lamRe : ℝ) * (getQ c.psiIm i.1 : ℝ) := by exact_mod_cast him
    rw [hsplit]
    dsimp [ψ] at hre_mul ⊢
    rw [hre_mul]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ratCast_re, Complex.ratCast_im,
        zero_mul, zero_sub]
      linarith
    · simp only [Complex.add_im, Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im,
        zero_mul, add_zero]
      linarith
  refine ⟨hPT, hpsi_ne, hu_ne, hpt_eq, heig_eq, ?_⟩
  intro lam hlam
  exact pt_unbroken_eigenvalue_real (schrodingerMatrixℂ c.N V (c.t : ℝ))
    (schrodingerMatrixℂ_comm_ptOp V (c.t : ℝ) hPT) ψ hpsi_ne lam u hu_ne hlam hpt_eq

/-- **Broadband WKB Ceiling Certificate**: certifies `gamowDisc V E_k dx ≤ gamowDisc Vbar E_k dx`
    simultaneously for every energy `E_k` in an array `energies`. -/
structure BroadbandWkbCert where
  energies : Array ℚ
  dx : ℚ
  Vbar : ℚ
  V : Array ℚ
  deriving Repr

def verifyBroadbandWkbCertB (c : BroadbandWkbCert) : Bool :=
  (0 ≤ c.dx) &&
  (c.V.all (fun v => decide (0 ≤ v))) &&
  ((List.range c.V.size).foldl (fun acc i => acc + getQ c.V i) 0 == (c.V.size : ℚ) * c.Vbar) &&
  (c.energies.all (fun E => decide (0 < E) && decide (2 * E ≤ c.Vbar)))

theorem verifyBroadbandWkbCertB_sound (c : BroadbandWkbCert)
    (hok : verifyBroadbandWkbCertB c = true) :
    ∀ k : Fin c.energies.size,
      gamowDisc (fun i : Fin c.V.size => (getQ c.V i.1 : ℝ)) (c.energies[k] : ℝ) (c.dx : ℝ) ≤
        gamowDisc (fun _ : Fin c.V.size => (c.Vbar : ℝ)) (c.energies[k] : ℝ) (c.dx : ℝ) := by
  intro k
  unfold verifyBroadbandWkbCertB at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Array.all_eq_true] at hok
  rcases hok with ⟨⟨⟨hdx, hVnonneg⟩, harea⟩, hEs⟩
  have hk := hEs k.1 k.isLt
  rcases hk with ⟨hEk, hVbar_k⟩
  have hV_r : ∀ i : Fin c.V.size, 0 ≤ (getQ c.V i.1 : ℝ) := by
    intro i
    have hi := hVnonneg i.1 i.isLt
    unfold getQ
    split_ifs
    · exact_mod_cast hi
    · exact False.elim (‹¬ i.1 < c.V.size› i.isLt)
  have harea_r : ∑ i : Fin c.V.size, (getQ c.V i.1 : ℝ) = (c.V.size : ℝ) * (c.Vbar : ℝ) := by
    have hfold : ((List.range c.V.size).foldl (fun acc i => acc + getQ c.V i) 0 : ℚ) =
        ∑ i : Fin c.V.size, getQ c.V i.1 := by
      clear harea hEs hVnonneg hdx hEk hVbar_k hV_r
      have hgen : ∀ (m : Nat) (init : ℚ),
          (List.range m).foldl (fun acc i => acc + getQ c.V i) init =
            init + ∑ i : Fin m, getQ c.V i.1 := by
        intro m
        induction m with
        | zero => intro init; simp
        | succ m ih =>
          intro init
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih init,
            Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          ring
      simpa using hgen c.V.size 0
    rw [hfold] at harea
    exact_mod_cast harea
  exact uniform_maximizes_gamowDisc (fun i : Fin c.V.size => (getQ c.V i.1 : ℝ))
    (c.energies[k] : ℝ) (c.dx : ℝ) (c.Vbar : ℝ) (by exact_mod_cast hEk) (by exact_mod_cast hdx)
    (by exact_mod_cast hVbar_k) hV_r harea_r

/-- Exact `ℚ[i]` 4-site Peierls Aharonov–Bohm plaquette certificate (`cos²φ + sin²φ = 1`). -/
structure Peierls2DCert where
  t : ℚ
  cosPhi : ℚ
  sinPhi : ℚ
  deriving Repr

def verifyPeierls2DCertB (c : Peierls2DCert) : Bool :=
  c.cosPhi ^ 2 + c.sinPhi ^ 2 == 1

theorem verifyPeierls2DCertB_sound (c : Peierls2DCert)
    (hok : verifyPeierls2DCertB c = true) :
    let z : ℂ := ⟨(c.cosPhi : ℝ), (c.sinPhi : ℝ)⟩
    let tHop : Fin 4 → Fin 4 → ℂ := fun u v =>
      if (u.1 = 0 ∧ v.1 = 1) then (-(c.t : ℝ) : ℂ) * z
      else if (u.1 = 1 ∧ v.1 = 0) then (-(c.t : ℝ) : ℂ) * star z
      else if ((u.1 + 1) % 4 = v.1 ∨ (v.1 + 1) % 4 = u.1) then (-(c.t : ℝ) : ℂ)
      else 0
    star z * z = 1 ∧ (peierlsHamiltonian 4 (fun _ => 2 * (c.t : ℝ)) tHop).IsHermitian := by
  intro z tHop
  unfold verifyPeierls2DCertB at hok
  simp only [beq_iff_eq] at hok
  have hunit : star z * z = 1 := by
    have hr : (c.cosPhi : ℝ) ^ 2 + (c.sinPhi : ℝ) ^ 2 = 1 := by exact_mod_cast hok
    apply Complex.ext
    · simp [z]; linarith
    · simp [z]; ring
  refine ⟨hunit, peierlsHamiltonian_isHermitian 4 _ tHop ?_⟩
  intro u v
  dsimp [tHop]
  fin_cases u <;> fin_cases v <;> simp

end QuantumCert
