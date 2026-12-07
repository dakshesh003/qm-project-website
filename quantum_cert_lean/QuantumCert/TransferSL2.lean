import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import QuantumCert.ScatteringWronskian

/-!
# Phase 3 Tier: SL(2, ℝ) Transfer Matrices, Random-Dimer Resonance & PT Pseudo-Unitarity
Formalizes:
1. Discrete 2×2 transfer step `transferStep c = !![c, -1; 1, 0]` satisfies `det = 1`.
2. Arbitrary chains of transfer steps preserve `det = 1` (`SL(2, ℝ)` group invariance).
3. **Random-Dimer Resonance Theorem (Dunlap–Wu–Phillips)**: at `c = 0` (`2 + 2 Δx² (V - E) = 0`),
   `(transferStep 0)^2 = -I`, so paired dimer impurities act purely as a global `-1` phase,
   preserving wave amplitude and guaranteeing reflectionless transmission (`T = 1`).
4. **PT-Symmetric Generalized Pseudo-Unitarity**: for any `M ∈ SL(2, ℂ)` with `M₀₀ = star M₁₁`
   and `M₁₁ ≠ 0`, `(1 - 1 / |M₁₁|²)² = (|M₁₀|² / |M₁₁|²) * (|M₀₁|² / |M₁₁|²)` (`|T - 1|² = R_L R_R`).
-/

namespace QuantumCert

open Matrix

/-- Single-site 2×2 transfer matrix for discrete Schrödinger step `ψ_{j-1} = c ψ_j - ψ_{j+1}`. -/
def transferStep {α : Type*} [Ring α] (c : α) : Matrix (Fin 2) (Fin 2) α :=
  !![c, -1; 1, 0]

/-- Product of a list of transfer matrices (left-to-right composition). -/
def transferChain {α : Type*} [CommRing α] (cs : List α) : Matrix (Fin 2) (Fin 2) α :=
  cs.foldl (fun acc c => transferStep c * acc) 1

theorem det_transferStep {α : Type*} [CommRing α] (c : α) :
    (transferStep c).det = 1 := by
  rw [Matrix.det_fin_two]
  simp [transferStep]

theorem det_transferChain {α : Type*} [CommRing α] (cs : List α) :
    (transferChain cs).det = 1 := by
  unfold transferChain
  have hgen : ∀ (l : List α) (M : Matrix (Fin 2) (Fin 2) α),
      M.det = 1 → (l.foldl (fun acc c => transferStep c * acc) M).det = 1 := by
    intro l
    induction l with
    | nil => intro M hM; exact hM
    | cons c rest ih =>
      intro M hM
      simp only [List.foldl_cons]
      apply ih
      rw [Matrix.det_mul, det_transferStep, hM, one_mul]
  exact hgen cs 1 Matrix.det_one

/-- **Random-Dimer Matrix Square (`M_dimer^2 = -I`)**:
    When `c = 0` (exact site resonance `2 + 2 Δx² (V - E) = 0`), two consecutive identical
    sites square to `-1`. -/
theorem dimer_square_neg_one {α : Type*} [Ring α] :
    transferStep (0 : α) * transferStep (0 : α) = -(1 : Matrix (Fin 2) (Fin 2) α) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [transferStep, Matrix.mul_apply]

/-- A resonant dimer pair flips the 2-component state vector by `-1`, preserving norm and current. -/
theorem dimer_pair_mulVec_neg {α : Type*} [CommRing α] (v : Fin 2 → α) :
    (transferStep (0 : α) * transferStep (0 : α)) *ᵥ v = -v := by
  rw [dimer_square_neg_one, Matrix.neg_mulVec, Matrix.one_mulVec]

/-- Inserting a resonant dimer pair `c = 0, 0` anywhere in a transfer chain flips sign at most. -/
theorem transferChain_dimer_insert {α : Type*} [CommRing α] (c1 c2 : List α) :
    transferChain (c1 ++ [0, 0] ++ c2) = -transferChain (c1 ++ c2) := by
  have hsplit : ∀ (l : List α) (M : Matrix (Fin 2) (Fin 2) α),
      l.foldl (fun acc c => transferStep c * acc) M =
        l.foldl (fun acc c => transferStep c * acc) 1 * M := by
    intro l
    induction l with
    | nil => intro M; simp
    | cons a rest ih =>
      intro M
      simp only [List.foldl_cons]
      rw [ih (transferStep a * M), ih (transferStep a * 1), Matrix.mul_assoc]
      simp
  unfold transferChain
  simp only [List.append_assoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [← Matrix.mul_assoc (transferStep (0 : α)) (transferStep (0 : α))]
  rw [dimer_square_neg_one, Matrix.neg_mul, Matrix.one_mul]
  rw [hsplit c2 (-c1.foldl (fun acc c => transferStep c * acc) 1)]
  rw [hsplit c2 (c1.foldl (fun acc c => transferStep c * acc) 1)]
  simp [Matrix.mul_neg]

/-- **PT-Symmetric Generalized Pseudo-Unitarity (`(1 - T)² = R_L R_R`)**:
    For any 2×2 complex transfer matrix with `M₀₀ M₁₁ - M₀₁ M₁₀ = 1` and PT-symmetry
    `M₀₀ = star M₁₁` (`M₁₁ ≠ 0`), `T = 1 / |M₁₁|²`, `R_L = |M₁₀|² / |M₁₁|²`, `R_R = |M₀₁|² / |M₁₁|²`
    obey `(1 - T)² = R_L * R_R` identically. -/
theorem pt_pseudo_unitarity_sq (M00 M01 M10 M11 : ℂ)
    (hdet : M00 * M11 - M01 * M10 = 1)
    (hpt : M00 = star M11)
    (h11 : M11 ≠ 0) :
    let T := 1 / absSq M11
    let R_L := absSq M10 / absSq M11
    let R_R := absSq M01 / absSq M11
    (1 - T) ^ 2 = R_L * R_R := by
  intro T R_L R_R
  have hM11_pos : absSq M11 ≠ 0 := fun h => h11 ((absSq_eq_zero_iff M11).mp h)
  have hprod : M00 * M11 = ((absSq M11 : ℝ) : ℂ) := by
    rw [hpt]
    unfold absSq
    apply Complex.ext
    · simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re]; ring
    · simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_im]; ring
  have hcross : M01 * M10 = ((absSq M11 - 1 : ℝ) : ℂ) := by
    have h1 : M01 * M10 = M00 * M11 - 1 := by
      calc
        M01 * M10 = M00 * M11 - (M00 * M11 - M01 * M10) := by ring
        _ = M00 * M11 - 1 := by rw [hdet]
    rw [h1, hprod]
    push_cast; ring
  have habs_cross : absSq (M01 * M10) = (absSq M11 - 1) ^ 2 := by
    rw [hcross]
    unfold absSq
    simp only [Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hmul_abs : absSq M10 * absSq M01 = (absSq M11 - 1) ^ 2 := by
    rw [mul_comm, ← absSq_mul, habs_cross]
  dsimp [T, R_L, R_R]
  field_simp [hM11_pos]
  linarith [hmul_abs]

end QuantumCert
