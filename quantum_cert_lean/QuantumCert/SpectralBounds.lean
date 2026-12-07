import QuantumCert.DiscreteHamiltonian
import Mathlib.Tactic.Push

/-!
# Tier 1B: Spectral Enclosure & Krylov–Bogoliubov Residual Bounds
1. **Gershgorin / Rayleigh Spectral Enclosure** for `schrodingerMatrix N V t`:
   every eigenvalue `λ` satisfies `V_min ≤ λ ≤ V_max + 4 * t` (matching `E_min`, `E_max` in `verify_pure_python.py`).
2. **Krylov–Bogoliubov Spectral Enclosure Theorem**:
   for any real Hermitian matrix `A`, trial eigenvalue `μ`, vector `ψ ≠ 0`, and bound `ε ≥ 0`,
   if `‖Aψ - μψ‖₂² ≤ ε² ‖ψ‖₂²`, then `∃ j, |λ_j - μ| ≤ ε`.
-/

namespace QuantumCert

open Matrix Finset

/-- For any real unitary matrix `U`, multiplying a vector preserves the Euclidean squared norm `dotProduct v v`. -/
theorem unitary_dotProduct_mulVec_self {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℝ) (v : n → ℝ) :
    dotProduct ((U : Matrix n n ℝ) *ᵥ v) ((U : Matrix n n ℝ) *ᵥ v) = dotProduct v v := by
  have hU : (star (U : Matrix n n ℝ)) * (U : Matrix n n ℝ) = 1 :=
    Unitary.coe_star_mul_self U
  calc
    dotProduct ((U : Matrix n n ℝ) *ᵥ v) ((U : Matrix n n ℝ) *ᵥ v)
        = dotProduct (v ᵥ* (U : Matrix n n ℝ)ᵀ) ((U : Matrix n n ℝ) *ᵥ v) := by
          rw [Matrix.vecMul_transpose]
    _ = dotProduct v ((U : Matrix n n ℝ)ᵀ *ᵥ ((U : Matrix n n ℝ) *ᵥ v)) := by
          rw [← Matrix.dotProduct_mulVec]
    _ = dotProduct v (((star (U : Matrix n n ℝ)) * (U : Matrix n n ℝ)) *ᵥ v) := by
          rw [Matrix.mulVec_mulVec]; rfl
    _ = dotProduct v ((1 : Matrix n n ℝ) *ᵥ v) := by rw [hU]
    _ = dotProduct v v := by rw [Matrix.one_mulVec]

/-- Krylov–Bogoliubov Residual Spectral Enclosure for any real Hermitian matrix `A`:
    if `‖Aψ - μψ‖₂² ≤ ε² ‖ψ‖₂²` with `ψ ≠ 0` and `0 ≤ ε`, then some eigenvalue `λ_j` satisfies `|λ_j - μ| ≤ ε`. -/
theorem krylov_bogoliubov_bound {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (μ ε : ℝ) (hε : 0 ≤ ε) (ψ : n → ℝ) (hψ : ψ ≠ 0)
    (hres : dotProduct (A *ᵥ ψ - μ • ψ) (A *ᵥ ψ - μ • ψ) ≤ ε ^ 2 * dotProduct ψ ψ) :
    ∃ j : n, |hA.eigenvalues j - μ| ≤ ε := by
  let U := hA.eigenvectorUnitary
  let Ustar : Matrix.unitaryGroup n ℝ := star U
  let φ : n → ℝ := (Ustar : Matrix n n ℝ) *ᵥ ψ
  let r : n → ℝ := A *ᵥ ψ - μ • ψ
  have hdiag : (Ustar : Matrix n n ℝ) * A * (U : Matrix n n ℝ) = Matrix.diagonal hA.eigenvalues := by
    have h := hA.conjStarAlgAut_star_eigenvectorUnitary
    simpa [U, Ustar, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id,
      Function.comp_def, Matrix.mul_assoc] using h
  have hU_mul : (U : Matrix n n ℝ) *ᵥ φ = ψ := by
    dsimp [φ, Ustar]
    rw [Matrix.mulVec_mulVec]
    have h1 : (U : Matrix n n ℝ) * (star (U : Matrix n n ℝ)) = 1 :=
      Unitary.coe_mul_star_self U
    rw [h1, Matrix.one_mulVec]
  have hr_trans : (Ustar : Matrix n n ℝ) *ᵥ r =
      fun j => (hA.eigenvalues j - μ) * φ j := by
    ext j
    have hAU : (Ustar : Matrix n n ℝ) *ᵥ (A *ᵥ ψ) = (Matrix.diagonal hA.eigenvalues) *ᵥ φ := by
      calc
        (Ustar : Matrix n n ℝ) *ᵥ (A *ᵥ ψ)
            = (Ustar : Matrix n n ℝ) *ᵥ (A *ᵥ ((U : Matrix n n ℝ) *ᵥ φ)) := by rw [hU_mul]
        _ = ((Ustar : Matrix n n ℝ) * A * (U : Matrix n n ℝ)) *ᵥ φ := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (Matrix.diagonal hA.eigenvalues) *ᵥ φ := by rw [hdiag]
    dsimp [r]
    rw [Matrix.mulVec_sub, Pi.sub_apply, hAU, Matrix.mulVec_smul, Pi.smul_apply,
      Matrix.mulVec_diagonal, smul_eq_mul]
    ring
  have hnorm_psi : dotProduct φ φ = dotProduct ψ ψ :=
    unitary_dotProduct_mulVec_self Ustar ψ
  have hnorm_r : dotProduct ((Ustar : Matrix n n ℝ) *ᵥ r) ((Ustar : Matrix n n ℝ) *ᵥ r) =
      dotProduct r r :=
    unitary_dotProduct_mulVec_self Ustar r
  have hsum_r : dotProduct r r = ∑ j : n, (hA.eigenvalues j - μ) ^ 2 * (φ j) ^ 2 := by
    rw [← hnorm_r, hr_trans]
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hsum_psi : dotProduct ψ ψ = ∑ j : n, (φ j) ^ 2 := by
    rw [← hnorm_psi]
    simp only [dotProduct, sq]
  have hpsi_pos : 0 < dotProduct ψ ψ := by
    have hge : 0 ≤ dotProduct ψ ψ := by
      rw [hsum_psi]
      exact Finset.sum_nonneg fun j _ => sq_nonneg _
    have hne : dotProduct ψ ψ ≠ 0 := by
      intro h0
      apply hψ
      ext i
      have hsq_le : (ψ i) ^ 2 ≤ dotProduct ψ ψ := by
        simp only [dotProduct, ← sq]
        exact Finset.single_le_sum (fun k _ => sq_nonneg (ψ k)) (Finset.mem_univ i)
      have hsq_eq : (ψ i) ^ 2 = 0 := le_antisymm (hsq_le.trans h0.le) (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq_eq
    exact lt_of_le_of_ne hge hne.symm
  by_contra hnone
  push Not at hnone
  have hlt_term : ∀ j : n, ε ^ 2 * (φ j) ^ 2 ≤ (hA.eigenvalues j - μ) ^ 2 * (φ j) ^ 2 := by
    intro j
    have hj : ε < |hA.eigenvalues j - μ| := hnone j
    have hsq : ε ^ 2 < (hA.eigenvalues j - μ) ^ 2 := by
      rw [← sq_abs (hA.eigenvalues j - μ)]
      exact sq_lt_sq' (by linarith) hj
    exact mul_le_mul_of_nonneg_right hsq.le (sq_nonneg _)
  -- Strictly greater on at least one nonzero `φ j`
  have hex : ∃ j : n, φ j ≠ 0 := by
    by_contra h0
    push Not at h0
    have hz : dotProduct ψ ψ = 0 := by
      rw [hsum_psi]
      exact Finset.sum_eq_zero fun j _ => by simp [h0 j]
    linarith
  rcases hex with ⟨j0, hj0⟩
  have hj0_strict : ε ^ 2 * (φ j0) ^ 2 < (hA.eigenvalues j0 - μ) ^ 2 * (φ j0) ^ 2 := by
    have hj : ε < |hA.eigenvalues j0 - μ| := hnone j0
    have hsq : ε ^ 2 < (hA.eigenvalues j0 - μ) ^ 2 := by
      rw [← sq_abs (hA.eigenvalues j0 - μ)]
      exact sq_lt_sq' (by linarith) hj
    exact mul_lt_mul_of_pos_right hsq (sq_pos_of_ne_zero hj0)
  have hstrict_sum : ∑ j : n, ε ^ 2 * (φ j) ^ 2 <
      ∑ j : n, (hA.eigenvalues j - μ) ^ 2 * (φ j) ^ 2 :=
    Finset.sum_lt_sum (fun j _ => hlt_term j) ⟨j0, Finset.mem_univ j0, hj0_strict⟩
  have hleft : ∑ j : n, ε ^ 2 * (φ j) ^ 2 = ε ^ 2 * dotProduct ψ ψ := by
    rw [← Finset.mul_sum, hsum_psi]
  rw [hleft, ← hsum_r] at hstrict_sum
  linarith

/-- Gershgorin / Rayleigh Spectral Enclosure for the 1D discrete Schrödinger Hamiltonian:
    every eigenvalue `λ` satisfies `V_min ≤ λ ≤ V_max + 4 * t` whenever `0 ≤ t`. -/
theorem schrodinger_gershgorin_bounds {n : ℕ} (V : Fin (n + 1) → ℝ) (t Vmin Vmax : ℝ)
    (ht : 0 ≤ t) (hmin : ∀ i, Vmin ≤ V i) (hmax : ∀ i, V i ≤ Vmax)
    (k : Fin (n + 1)) :
    let hH := schrodingerMatrix_isHermitian (n + 1) V t
    Vmin ≤ hH.eigenvalues k ∧ hH.eigenvalues k ≤ Vmax + 4 * t := by
  intro hH
  let ψ : Fin (n + 1) → ℝ := ⇑(hH.eigenvectorBasis k)
  have hnorm1 : dotProduct ψ ψ = 1 := by
    have ho := hH.eigenvectorBasis.orthonormal.1 k
    have hn : ‖hH.eigenvectorBasis k‖ ^ 2 = 1 := by rw [ho, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hn
    simpa [ψ, Real.norm_eq_abs, sq_abs, dotProduct, sq] using hn
  have heig : schrodingerMatrix (n + 1) V t *ᵥ ψ = hH.eigenvalues k • ψ :=
    hH.mulVec_eigenvectorBasis k
  have hval : dotProduct ψ (schrodingerMatrix (n + 1) V t *ᵥ ψ) = hH.eigenvalues k := by
    rw [heig, dotProduct_smul, hnorm1, smul_eq_mul, mul_one]
  rw [rayleigh_quotient_eq] at hval
  have hdiff_nonneg : 0 ≤ ∑ m : Fin n, (ψ m.succ - ψ m.castSucc) ^ 2 :=
    Finset.sum_nonneg fun m _ => sq_nonneg _
  have hbdry_nonneg : 0 ≤ (ψ 0) ^ 2 + (ψ (Fin.last n)) ^ 2 := by positivity
  have hV_low : Vmin ≤ ∑ i : Fin (n + 1), V i * (ψ i) ^ 2 := by
    have hsum1 : ∑ i : Fin (n + 1), Vmin * (ψ i) ^ 2 = Vmin := by
      rw [← Finset.mul_sum]
      have hd : ∑ i : Fin (n + 1), (ψ i) ^ 2 = 1 := by
        simpa [dotProduct, sq] using hnorm1
      rw [hd, mul_one]
    calc
      Vmin = ∑ i : Fin (n + 1), Vmin * (ψ i) ^ 2 := hsum1.symm
      _ ≤ ∑ i : Fin (n + 1), V i * (ψ i) ^ 2 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hmin i) (sq_nonneg _)
  have hV_high : ∑ i : Fin (n + 1), V i * (ψ i) ^ 2 ≤ Vmax := by
    have hsum1 : ∑ i : Fin (n + 1), Vmax * (ψ i) ^ 2 = Vmax := by
      rw [← Finset.mul_sum]
      have hd : ∑ i : Fin (n + 1), (ψ i) ^ 2 = 1 := by
        simpa [dotProduct, sq] using hnorm1
      rw [hd, mul_one]
    calc
      ∑ i : Fin (n + 1), V i * (ψ i) ^ 2 ≤ ∑ i : Fin (n + 1), Vmax * (ψ i) ^ 2 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hmax i) (sq_nonneg _)
      _ = Vmax := hsum1
  have hkin_upper : (∑ m : Fin n, (ψ m.succ - ψ m.castSucc) ^ 2) +
      ((ψ 0) ^ 2 + (ψ (Fin.last n)) ^ 2) ≤ 4 := by
    have hsq_le : ∀ m : Fin n,
        (ψ m.succ - ψ m.castSucc) ^ 2 ≤ 2 * (ψ m.succ) ^ 2 + 2 * (ψ m.castSucc) ^ 2 := by
      intro m; nlinarith [sq_nonneg (ψ m.succ + ψ m.castSucc)]
    have hs1 : ∑ m : Fin n, (ψ m.succ) ^ 2 + (ψ 0) ^ 2 = 1 := by
      have := Fin.sum_univ_succ (fun i : Fin (n + 1) => (ψ i) ^ 2)
      have hd : ∑ i : Fin (n + 1), (ψ i) ^ 2 = 1 := by simpa [dotProduct, sq] using hnorm1
      linarith
    have hs2 : ∑ m : Fin n, (ψ m.castSucc) ^ 2 + (ψ (Fin.last n)) ^ 2 = 1 := by
      have := Fin.sum_univ_castSucc (fun i : Fin (n + 1) => (ψ i) ^ 2)
      have hd : ∑ i : Fin (n + 1), (ψ i) ^ 2 = 1 := by simpa [dotProduct, sq] using hnorm1
      linarith
    have hsum_le : ∑ m : Fin n, (ψ m.succ - ψ m.castSucc) ^ 2 ≤
        2 * ∑ m : Fin n, (ψ m.succ) ^ 2 + 2 * ∑ m : Fin n, (ψ m.castSucc) ^ 2 := by
      calc
        ∑ m : Fin n, (ψ m.succ - ψ m.castSucc) ^ 2
            ≤ ∑ m : Fin n, (2 * (ψ m.succ) ^ 2 + 2 * (ψ m.castSucc) ^ 2) :=
              Finset.sum_le_sum fun m _ => hsq_le m
        _ = 2 * ∑ m : Fin n, (ψ m.succ) ^ 2 + 2 * ∑ m : Fin n, (ψ m.castSucc) ^ 2 := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h0_le : (ψ 0) ^ 2 ≤ 1 := by
      have : 0 ≤ ∑ m : Fin n, (ψ m.succ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    have hlast_le : (ψ (Fin.last n)) ^ 2 ≤ 1 := by
      have : 0 ≤ ∑ m : Fin n, (ψ m.castSucc) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    linarith
  constructor
  · have : 0 ≤ t * (∑ m : Fin n, (ψ m.succ - ψ m.castSucc) ^ 2) := mul_nonneg ht hdiff_nonneg
    have : 0 ≤ t * ((ψ 0) ^ 2 + (ψ (Fin.last n)) ^ 2) := mul_nonneg ht hbdry_nonneg
    linarith
  · have hkin_mul : t * ((∑ m : Fin n, (ψ m.succ - ψ m.castSucc) ^ 2) +
        ((ψ 0) ^ 2 + (ψ (Fin.last n)) ^ 2)) ≤ 4 * t := by
      nlinarith
    linarith

end QuantumCert
