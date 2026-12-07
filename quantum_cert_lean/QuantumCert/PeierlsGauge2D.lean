import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Tactic.Ring
import QuantumCert.CayleyUnitarity

/-!
# Phase 3 Tier: 2D Peierls-Substituted Aharonov–Bohm Lattice Hamiltonians
Formalizes arbitrary graph/2D lattice Hamiltonians with complex Peierls hopping phases
(`H_{uv} = t_{uv}` with `t_{uv} = star (t_{vu})`, e.g. `t₀ * exp(i θ_{uv})`):
1. Any skew-conjugate hopping matrix `t u v = star (t v u)` and real onsite potential
   `V : Fin N → ℝ` defines a strictly Hermitian operator (`Hᴴ = H`).
2. Local `U(1)` gauge transformations `(gaugeTransform g ψ)_u = g_u * ψ_u` (`|g_u| = 1`)
   preserve `ℓ²`-norm and map `H(V, t)` unitarily to `H(V, t')` with
   `t'_{uv} = g_u * t_{uv} * star g_v`, leaving all energy expectation values invariant.
-/

namespace QuantumCert

open Matrix Finset

/-- General 2D/graph Peierls-substituted tight-binding Hamiltonian on `N` sites. -/
def peierlsHamiltonian (N : ℕ) (V : Fin N → ℝ) (t : Fin N → Fin N → ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun u v => (if u = v then (V u : ℂ) else 0) + t u v

/-- **Hermiticity of Peierls Gauge Hamiltonians**:
    Whenever `t u v = star (t v u)` for all links `(u, v)`, `peierlsHamiltonian N V t` is Hermitian. -/
theorem peierlsHamiltonian_isHermitian (N : ℕ) (V : Fin N → ℝ) (t : Fin N → Fin N → ℂ)
    (ht : ∀ u v : Fin N, t u v = star (t v u)) :
    (peierlsHamiltonian N V t).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext u v
  simp only [Matrix.conjTranspose_apply, peierlsHamiltonian, Matrix.of_apply, star_add]
  have hdiag : star (if v = u then (V v : ℂ) else 0) = if u = v then (V u : ℂ) else 0 := by
    by_cases h : u = v
    · subst h; simp
    · have h' : v ≠ u := Ne.symm h
      simp [h, h']
  rw [hdiag, ← ht u v]

/-- Local `U(1)` gauge transformation on site wavefunctions: `ψ'_u = g_u * ψ_u`. -/
def gaugeTransform {N : ℕ} (g ψ : Fin N → ℂ) : Fin N → ℂ := fun u => g u * ψ u

/-- Transformed hopping matrix under local `U(1)` gauge `g`: `t'_{uv} = g_u * t_{uv} * star g_v`. -/
def gaugeHop {N : ℕ} (g : Fin N → ℂ) (t : Fin N → Fin N → ℂ) : Fin N → Fin N → ℂ :=
  fun u v => g u * t u v * star (g v)

theorem gaugeHop_skew {N : ℕ} (g : Fin N → ℂ) (t : Fin N → Fin N → ℂ)
    (ht : ∀ u v : Fin N, t u v = star (t v u)) :
    ∀ u v : Fin N, gaugeHop g t u v = star (gaugeHop g t v u) := by
  intro u v
  unfold gaugeHop
  rw [ht u v]
  simp only [star_mul, star_star]
  ring

theorem gaugeTransform_preserves_normSq {N : ℕ} (g ψ : Fin N → ℂ)
    (hg : ∀ u : Fin N, star (g u) * g u = 1) :
    normSqℂ (gaugeTransform g ψ) = normSqℂ ψ := by
  unfold normSqℂ dotProduct gaugeTransform
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  have h1 : star (g u * ψ u) * (g u * ψ u) =
      (star (g u) * g u) * (star (ψ u) * ψ u) := by
    rw [star_mul]
    ring
  simp only [Pi.star_apply]
  rw [h1, hg u, one_mul]

/-- **U(1) Gauge Covariance of Peierls Expectation Values**:
    `⟨g ψ, H(V, gaugeHop g t) (g ψ)⟩ = ⟨ψ, H(V, t) ψ⟩` whenever `|g_u|² = 1` for all `u`. -/
theorem peierls_gauge_expectation_invariant (N : ℕ) (V : Fin N → ℝ) (t : Fin N → Fin N → ℂ)
    (g ψ : Fin N → ℂ) (hg : ∀ u : Fin N, star (g u) * g u = 1) :
    dotProduct (star (gaugeTransform g ψ))
        (peierlsHamiltonian N V (gaugeHop g t) *ᵥ gaugeTransform g ψ) =
      dotProduct (star ψ) (peierlsHamiltonian N V t *ᵥ ψ) := by
  simp only [Matrix.mulVec, dotProduct, peierlsHamiltonian, gaugeTransform, gaugeHop,
    Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte]
    have hgu : star (g u) * g u = 1 := hg u
    calc
      star (g u * ψ u) * (((V u : ℂ) + g u * t u u * star (g u)) * (g u * ψ u))
          = (star (g u) * g u) * (star (ψ u) * ((V u : ℂ) * ψ u))
            + (star (g u) * g u) * (star (g u) * g u) * (star (ψ u) * (t u u * ψ u)) := by
              simp only [star_mul]; ring
      _ = 1 * (star (ψ u) * ((V u : ℂ) * ψ u))
            + 1 * 1 * (star (ψ u) * (t u u * ψ u)) := by rw [hgu]
      _ = star (ψ u) * (((V u : ℂ) + t u u) * ψ u) := by ring
  · simp only [huv, ↓reduceIte]
    have hgu : star (g u) * g u = 1 := hg u
    have hgv : star (g v) * g v = 1 := hg v
    calc
      star (g u * ψ u) * ((0 + g u * t u v * star (g v)) * (g v * ψ v))
          = (star (g u) * g u) * (star (g v) * g v) * (star (ψ u) * (t u v * ψ v)) := by
              simp only [star_mul]; ring
      _ = 1 * 1 * (star (ψ u) * (t u v * ψ v)) := by rw [hgu, hgv]
      _ = star (ψ u) * ((0 + t u v) * ψ v) := by ring

end QuantumCert
