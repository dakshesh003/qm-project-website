import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-!
# Tier 3B: Discrete $\mathcal{PT}$-Symmetry & Spontaneous Spectral Breaking
Formalizes the non-Hermitian $\mathcal{PT}$-symmetric quantum well from `/root/qm_project/day8_pt_symmetry.py`:
  `V(x) = -iγ` (`x < 0`), `+iγ` (`x > 0`), `0` (`x = 0`).
Proves:
1. Discrete parity-time operator `ptOp` is an antilinear involution `(PT)² = I`.
2. Any complex potential satisfying `V(N-1-i) = conj(V(i))` yields a `PT`-commuting Hamiltonian
   `tridiagSchrodingerℂ N V t`.
3. Eigenvalues of any `PT`-commuting Hamiltonian occur in complex-conjugate pairs `{λ, star λ}`.
4. Any unbroken `PT`-eigenstate (`ptOp ψ = u • ψ` with `u ≠ 0`) forces `λ.im = 0` (strictly real spectrum).
-/

namespace QuantumCert

open Matrix Finset

/-- Spatial-reversal index `N - 1 - i` on `Fin N`. -/
def revIdx {N : ℕ} (i : Fin N) : Fin N := ⟨N - 1 - i.1, by omega⟩

@[simp]
theorem revIdx_revIdx {N : ℕ} (i : Fin N) : revIdx (revIdx i) = i := by
  ext; simp [revIdx]; omega

theorem revIdx_succ_eq_pred {N : ℕ} (i j : Fin N) :
    ((revIdx i : ℕ) + 1 = (revIdx j : ℕ)) ↔ ((j : ℕ) + 1 = (i : ℕ)) := by
  simp only [revIdx]
  omega

/-- Discrete antilinear $\mathcal{PT}$ operator on `Fin N → ℂ`: `(PT ψ)_i = conj(ψ_{N-1-i})`. -/
def ptOp {N : ℕ} (ψ : Fin N → ℂ) : Fin N → ℂ := fun i => star (ψ (revIdx i))

@[simp]
theorem ptOp_involutive {N : ℕ} (ψ : Fin N → ℂ) : ptOp (ptOp ψ) = ψ := by
  ext i
  simp [ptOp, revIdx_revIdx]

theorem ptOp_smul {N : ℕ} (c : ℂ) (ψ : Fin N → ℂ) :
    ptOp (c • ψ) = (star c) • ptOp ψ := by
  ext i
  simp [ptOp]

theorem ptOp_add {N : ℕ} (u v : Fin N → ℂ) :
    ptOp (u + v) = ptOp u + ptOp v := by
  ext i
  simp [ptOp]

theorem ptOp_ne_zero {N : ℕ} {ψ : Fin N → ℂ} (hψ : ψ ≠ 0) : ptOp ψ ≠ 0 := by
  intro h
  apply hψ
  calc
    ψ = ptOp (ptOp ψ) := (ptOp_involutive ψ).symm
    _ = ptOp 0 := by rw [h]
    _ = 0 := by ext i; simp [ptOp]

/-- Complex tridiagonal finite-difference Schrödinger matrix with complex potential `V : Fin N → ℂ`. -/
def schrodingerMatrixℂ (N : ℕ) (V : Fin N → ℂ) (t : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j =>
    (if i = j then ((2 * t : ℝ) : ℂ) + V i else 0)
    - (if (i : ℕ) + 1 = (j : ℕ) then (t : ℂ) else 0)
    - (if (j : ℕ) + 1 = (i : ℕ) then (t : ℂ) else 0)

/-- Predicate asserting a potential `V` is $\mathcal{PT}$-symmetric: `V(N - 1 - i) = conj(V(i))`. -/
def IsPTSymmetricPotential {N : ℕ} (V : Fin N → ℂ) : Prop :=
  ∀ i : Fin N, V (revIdx i) = star (V i)

/-- The canonical step gain/loss potential from `day8_pt_symmetry.py` is $\mathcal{PT}$-symmetric
    on any symmetric odd- or even-centered grid where `x (revIdx i) = - x i`. -/
theorem step_gain_loss_isPTSymmetric {N : ℕ} (x : Fin N → ℝ) (γ : ℝ)
    (hx_sym : ∀ i : Fin N, x (revIdx i) = - x i) :
    let V : Fin N → ℂ := fun i =>
      if x i < 0 then -(Complex.I * (γ : ℂ))
      else if 0 < x i then Complex.I * (γ : ℂ)
      else 0
    IsPTSymmetricPotential V := by
  intro V i
  dsimp [V]
  rw [hx_sym i]
  by_cases hneg : x i < 0
  · have hpos : 0 < - x i := by linarith
    have hnot : ¬ (- x i < 0) := by linarith
    simp [hneg, hpos, hnot]
  · by_cases hpos : 0 < x i
    · have hneg' : - x i < 0 := by linarith
      simp [hneg, hpos, hneg']
    · have h0 : x i = 0 := by linarith
      simp [h0]

/-- **$\mathcal{PT}$ Commutation Theorem**:
    If `V` is $\mathcal{PT}$-symmetric, then `H = schrodingerMatrixℂ N V t` commutes with `ptOp`:
    `H *ᵥ (ptOp ψ) = ptOp (H *ᵥ ψ)` for every state vector `ψ`. -/
theorem schrodingerMatrixℂ_comm_ptOp {N : ℕ} (V : Fin N → ℂ) (t : ℝ)
    (hPT : IsPTSymmetricPotential V) (ψ : Fin N → ℂ) :
    schrodingerMatrixℂ N V t *ᵥ ptOp ψ = ptOp (schrodingerMatrixℂ N V t *ᵥ ψ) := by
  ext i
  simp only [mulVec, dotProduct, ptOp]
  rw [← starRingEnd_apply (R := ℂ), map_sum]
  -- Reindex the RHS sum by `j ↦ revIdx j`
  have hbij : (∑ j : Fin N, starRingEnd ℂ (schrodingerMatrixℂ N V t (revIdx i) j * ψ j)) =
      ∑ j : Fin N, starRingEnd ℂ (schrodingerMatrixℂ N V t (revIdx i) (revIdx j) * ψ (revIdx j)) := by
    refine Fintype.sum_equiv (Equiv.mk revIdx revIdx revIdx_revIdx revIdx_revIdx) _ _ ?_
    intro j; simp [revIdx_revIdx]
  rw [hbij]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, starRingEnd_apply, starRingEnd_apply]
  have hentry : schrodingerMatrixℂ N V t i j = star (schrodingerMatrixℂ N V t (revIdx i) (revIdx j)) := by
    simp only [schrodingerMatrixℂ, Matrix.of_apply]
    have heq_ij : (revIdx i = revIdx j) ↔ (i = j) := by
      constructor
      · intro h; simpa [revIdx_revIdx] using congrArg revIdx h
      · intro h; subst h; rfl
    have h1 : ((revIdx i : ℕ) + 1 = (revIdx j : ℕ)) ↔ ((j : ℕ) + 1 = (i : ℕ)) :=
      revIdx_succ_eq_pred i j
    have h2 : ((revIdx j : ℕ) + 1 = (revIdx i : ℕ)) ↔ ((i : ℕ) + 1 = (j : ℕ)) :=
      revIdx_succ_eq_pred j i
    simp only [heq_ij, h1, h2]
    have hV : V i = star (V (revIdx i)) := by
      have := hPT i
      rw [this, star_star]
    simp only [star_sub]
    split_ifs <;> simp [Complex.star_def, hV]
  rw [← hentry]

/-- **Conjugate Eigenpair Theorem**:
    If `H` commutes with `ptOp` and `H *ᵥ ψ = λ • ψ` with `ψ ≠ 0`,
    then `ptOp ψ ≠ 0` is an eigenvector of `H` with eigenvalue `star λ`. -/
theorem pt_conjugate_eigenpair {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)
    (hcomm : ∀ v, H *ᵥ ptOp v = ptOp (H *ᵥ v))
    (ψ : Fin N → ℂ) (hψ : ψ ≠ 0) (lam : ℂ) (heig : H *ᵥ ψ = lam • ψ) :
    ptOp ψ ≠ 0 ∧ H *ᵥ ptOp ψ = (star lam) • ptOp ψ := by
  refine ⟨ptOp_ne_zero hψ, ?_⟩
  rw [hcomm ψ, heig, ptOp_smul]

/-- **Unbroken $\mathcal{PT}$-Symmetry Forces Real Spectrum**:
    If `H` commutes with `ptOp` and `ψ ≠ 0` is a simultaneous eigenstate of `H` (`H *ᵥ ψ = λ • ψ`)
    and `ptOp` (`ptOp ψ = u • ψ` with `u ≠ 0`), then `λ.im = 0` (`λ ∈ ℝ`). -/
theorem pt_unbroken_eigenvalue_real {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)
    (hcomm : ∀ v, H *ᵥ ptOp v = ptOp (H *ᵥ v))
    (ψ : Fin N → ℂ) (hψ : ψ ≠ 0) (lam u : ℂ) (hu : u ≠ 0)
    (heig : H *ᵥ ψ = lam • ψ) (hpt : ptOp ψ = u • ψ) :
    lam.im = 0 := by
  have h1 : H *ᵥ ptOp ψ = (star lam) • ptOp ψ := (pt_conjugate_eigenpair H hcomm ψ hψ lam heig).2
  have h2 : H *ᵥ ptOp ψ = (u * lam) • ψ := by
    rw [hpt, Matrix.mulVec_smul, heig, smul_smul]
  have h3 : (star lam) • ptOp ψ = (star lam * u) • ψ := by
    rw [hpt, smul_smul]
  have hdiff : ((star lam - lam) * u) • ψ = 0 := by
    have heq : (star lam * u) • ψ = (u * lam) • ψ := h3.symm.trans (h1.symm.trans h2)
    have hsub : (star lam * u) • ψ - (u * lam) • ψ = 0 := sub_eq_zero.mpr heq
    have hcoeff : ((star lam - lam) * u) • ψ = (star lam * u) • ψ - (u * lam) • ψ := by
      ext i; simp; ring
    rw [hcoeff, hsub]
  -- Since `ψ ≠ 0`, pick `i` with `ψ i ≠ 0` to deduce `(star lam - lam) * u = 0`
  have hex : ∃ i : Fin N, ψ i ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hψ (funext h0)
  rcases hex with ⟨i, hi⟩
  have hcomp : (star lam - lam) * u * ψ i = 0 := by
    simpa [Pi.smul_apply, smul_eq_mul, mul_assoc] using congrFun hdiff i
  have hprod : (star lam - lam) * u = 0 := (mul_eq_zero.mp hcomp).resolve_right hi
  have hstar_eq : star lam = lam := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hu)
  have him : (star lam).im = lam.im := congrArg Complex.im hstar_eq
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

end QuantumCert
