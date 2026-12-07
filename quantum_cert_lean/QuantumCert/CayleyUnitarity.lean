import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Tier 4B: Crank–Nicolson Cayley Propagator Unitarity
Formalizes the time-evolution step from `/root/qm_project/day6_wavepacket.py`:
  `(I + i * (dt / 2) * H) * ψ_{n+1} = (I - i * (dt / 2) * H) * ψ_n`
Proves that for ANY Hermitian matrix `H : Matrix n n ℂ` and `α : ℝ` (`α = dt / 2`):
1. `normSqℂ ((1 ± iα H) *ᵥ v) = normSqℂ v + α^2 * normSqℂ (H *ᵥ v)`.
2. `1 + (Complex.I * α) • H` is invertible (`IsUnit`), because its kernel is trivial.
3. Any solution pair satisfying `(1 + iα H) *ᵥ ψ_next = (1 - iα H) *ᵥ ψ_curr`
   exactly preserves the `ℓ²`-norm: `normSqℂ ψ_next = normSqℂ ψ_curr`.
-/

namespace QuantumCert

open Matrix Finset

/-- Squared `ℓ²`-norm over `ℂ`: `∑ i, (re (v i))² + (im (v i))² = re (dotProduct (star v) v)`. -/
def normSqℂ {n : Type*} [Fintype n] (v : n → ℂ) : ℝ :=
  (dotProduct (star v) v).re

theorem normSqℂ_eq_sum {n : Type*} [Fintype n] (v : n → ℂ) :
    normSqℂ v = ∑ i : n, ((v i).re ^ 2 + (v i).im ^ 2) := by
  unfold normSqℂ dotProduct
  simp only [Complex.re_sum, Pi.star_apply, Complex.star_def, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem normSqℂ_nonneg {n : Type*} [Fintype n] (v : n → ℂ) : 0 ≤ normSqℂ v := by
  rw [normSqℂ_eq_sum]
  exact Finset.sum_nonneg fun i _ => by positivity

theorem normSqℂ_eq_zero_iff {n : Type*} [Fintype n] (v : n → ℂ) :
    normSqℂ v = 0 ↔ v = 0 := by
  rw [normSqℂ_eq_sum]
  constructor
  · intro h
    ext i
    have hle : (v i).re ^ 2 + (v i).im ^ 2 ≤ ∑ j : n, ((v j).re ^ 2 + (v j).im ^ 2) :=
      Finset.single_le_sum (f := fun j => (v j).re ^ 2 + (v j).im ^ 2)
        (fun j _ => by positivity) (Finset.mem_univ i)
    have h0 : (v i).re ^ 2 + (v i).im ^ 2 = 0 := le_antisymm (hle.trans h.le) (by positivity)
    apply Complex.ext <;> simp
    · nlinarith [sq_nonneg (v i).re, sq_nonneg (v i).im]
    · nlinarith [sq_nonneg (v i).re, sq_nonneg (v i).im]
  · intro h; subst h; simp

/-- Hermitian inner-product symmetry: `dotProduct (star (H *ᵥ v)) v = dotProduct (star v) (H *ᵥ v)`. -/
theorem hermitian_dotProduct_symm {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (v : n → ℂ) :
    dotProduct (star (H *ᵥ v)) v = dotProduct (star v) (H *ᵥ v) := by
  calc
    dotProduct (star (H *ᵥ v)) v
        = dotProduct (star v ᵥ* Hᴴ) v := by rw [Matrix.star_mulVec]
    _ = dotProduct (star v ᵥ* H) v := by rw [hH.eq]
    _ = dotProduct (star v) (H *ᵥ v) := by rw [← Matrix.dotProduct_mulVec]

/-- Core Cayley Pythagorean identity for Hermitian `H` and real `α`:
    `‖(1 + s * i * α H) v‖² = ‖v‖² + α² ‖H v‖²` for any sign `s : ℝ` with `s^2 = 1`. -/
theorem cayley_norm_identity {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (α : ℝ) (s : ℝ) (hs : s ^ 2 = 1) (v : n → ℂ) :
    normSqℂ ((1 + (Complex.I * ((s * α : ℝ) : ℂ)) • H) *ᵥ v) =
      normSqℂ v + α ^ 2 * normSqℂ (H *ᵥ v) := by
  let c : ℂ := Complex.I * ((s * α : ℝ) : ℂ)
  have hc_star : star c = -c := by
    dsimp [c]
    simp [mul_comm]
  have hc_sq : star c * c = ((α ^ 2 : ℝ) : ℂ) := by
    rw [hc_star]
    dsimp [c]
    have hs_c : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
    calc
      -(Complex.I * ((s * α : ℝ) : ℂ)) * (Complex.I * ((s * α : ℝ) : ℂ))
          = -(Complex.I * Complex.I) * (((s : ℂ) ^ 2) * ((α : ℂ) ^ 2)) := by push_cast; ring
      _ = -(-1) * (1 * ((α : ℂ) ^ 2)) := by rw [Complex.I_mul_I, hs_c]
      _ = ((α ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have hw : (1 + c • H) *ᵥ v = v + c • (H *ᵥ v) := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  have hstar_w : star ((1 + c • H) *ᵥ v) = star v + (-c) • star (H *ᵥ v) := by
    rw [hw]
    ext i
    simp [hc_star]
  have hdot : dotProduct (star ((1 + c • H) *ᵥ v)) ((1 + c • H) *ᵥ v) =
      dotProduct (star v) v + ((α ^ 2 : ℝ) : ℂ) * dotProduct (star (H *ᵥ v)) (H *ᵥ v) := by
    rw [hstar_w, hw]
    have hsymm := hermitian_dotProduct_symm hH v
    simp only [dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [hsymm]
    have hmul : -(c * (c * dotProduct (star (H *ᵥ v)) (H *ᵥ v))) =
        ((α ^ 2 : ℝ) : ℂ) * dotProduct (star (H *ᵥ v)) (H *ᵥ v) := by
      calc
        -(c * (c * dotProduct (star (H *ᵥ v)) (H *ᵥ v)))
            = ((-c) * c) * dotProduct (star (H *ᵥ v)) (H *ᵥ v) := by ring
        _ = (star c * c) * dotProduct (star (H *ᵥ v)) (H *ᵥ v) := by rw [hc_star]
        _ = ((α ^ 2 : ℝ) : ℂ) * dotProduct (star (H *ᵥ v)) (H *ᵥ v) := by rw [hc_sq]
    calc
      star v ⬝ᵥ v + -c * star v ⬝ᵥ H *ᵥ v + c * (star v ⬝ᵥ H *ᵥ v + -c * star (H *ᵥ v) ⬝ᵥ H *ᵥ v)
          = star v ⬝ᵥ v + -(c * (c * star (H *ᵥ v) ⬝ᵥ H *ᵥ v)) := by ring
      _ = star v ⬝ᵥ v + ↑(α ^ 2) * star (H *ᵥ v) ⬝ᵥ H *ᵥ v := by rw [hmul]
  unfold normSqℂ
  rw [hdot, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- The Crank–Nicolson left-hand operator `I + i * α * H` is invertible for every Hermitian `H` and `α : ℝ`. -/
theorem crankNicolson_lhs_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (α : ℝ) :
    IsUnit (1 + (Complex.I * (α : ℂ)) • H) := by
  let A : Matrix n n ℂ := 1 + (Complex.I * (α : ℂ)) • H
  change IsUnit A
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hid := cayley_norm_identity hH α 1 (by norm_num) v
  have hA : (1 + (Complex.I * ((1 * α : ℝ) : ℂ)) • H) *ᵥ v = 0 := by
    simpa [A, one_mul] using hv0
  have h0_norm : normSqℂ (0 : n → ℂ) = 0 := (normSqℂ_eq_zero_iff (0 : n → ℂ)).mpr rfl
  rw [hA, h0_norm] at hid
  have hn1 : 0 ≤ normSqℂ v := normSqℂ_nonneg v
  have hn2 : 0 ≤ α ^ 2 * normSqℂ (H *ᵥ v) := mul_nonneg (sq_nonneg α) (normSqℂ_nonneg _)
  have h0 : normSqℂ v = 0 := by linarith
  exact hv_ne ((normSqℂ_eq_zero_iff v).mp h0)

/-- **Exact Crank–Nicolson Unitarity**:
    If `(1 + iα H) *ᵥ ψ_next = (1 - iα H) *ᵥ ψ_curr` with `H` Hermitian and `α : ℝ`,
    then `‖ψ_next‖₂² = ‖ψ_curr‖₂²` identically. -/
theorem crankNicolson_preserves_norm {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (α : ℝ) (ψ_curr ψ_next : n → ℂ)
    (hstep : (1 + (Complex.I * (α : ℂ)) • H) *ᵥ ψ_next =
      (1 - (Complex.I * (α : ℂ)) • H) *ᵥ ψ_curr) :
    normSqℂ ψ_next = normSqℂ ψ_curr := by
  let c : ℂ := Complex.I * (α : ℂ)
  let A : Matrix n n ℂ := 1 + c • H
  let B : Matrix n n ℂ := 1 - c • H
  have hA_unit : IsUnit A := crankNicolson_lhs_isUnit hH α
  rcases hA_unit with ⟨uA, huA⟩
  have hAinv_mul : A * (↑uA⁻¹ : Matrix n n ℂ) = 1 := by rw [← huA]; exact Units.mul_inv uA
  have hAinv_mul' : (↑uA⁻¹ : Matrix n n ℂ) * A = 1 := by rw [← huA]; exact Units.inv_mul uA
  have hcomm : A * B = B * A := by
    dsimp [A, B]
    ext i j
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  let y : n → ℂ := (↑uA⁻¹ : Matrix n n ℂ) *ᵥ ψ_curr
  have hy_curr : A *ᵥ y = ψ_curr := by
    dsimp [y]
    rw [Matrix.mulVec_mulVec, hAinv_mul, Matrix.one_mulVec]
  have hy_next : ψ_next = B *ᵥ y := by
    have hAB : A *ᵥ (B *ᵥ y) = B *ᵥ ψ_curr := by
      calc
        A *ᵥ (B *ᵥ y) = (A * B) *ᵥ y := by rw [Matrix.mulVec_mulVec]
        _ = (B * A) *ᵥ y := by rw [hcomm]
        _ = B *ᵥ (A *ᵥ y) := by rw [← Matrix.mulVec_mulVec]
        _ = B *ᵥ ψ_curr := by rw [hy_curr]
    have hEq : A *ᵥ ψ_next = A *ᵥ (B *ᵥ y) := by
      simpa [A, B, c] using hstep.trans hAB.symm
    calc
      ψ_next = ((↑uA⁻¹ : Matrix n n ℂ) * A) *ᵥ ψ_next := by rw [hAinv_mul', Matrix.one_mulVec]
      _ = (↑uA⁻¹ : Matrix n n ℂ) *ᵥ (A *ᵥ ψ_next) := by rw [← Matrix.mulVec_mulVec]
      _ = (↑uA⁻¹ : Matrix n n ℂ) *ᵥ (A *ᵥ (B *ᵥ y)) := by rw [hEq]
      _ = ((↑uA⁻¹ : Matrix n n ℂ) * A) *ᵥ (B *ᵥ y) := by rw [Matrix.mulVec_mulVec]
      _ = B *ᵥ y := by rw [hAinv_mul', Matrix.one_mulVec]
  have h1 : normSqℂ (B *ᵥ y) = normSqℂ y + α ^ 2 * normSqℂ (H *ᵥ y) := by
    have hB_eq : B = 1 + (Complex.I * (((-1 : ℝ) * α : ℝ) : ℂ)) • H := by
      dsimp [B, c]
      ext i j
      simp [sub_eq_add_neg]
    rw [hB_eq]
    exact cayley_norm_identity hH α (-1) (by norm_num) y
  have h2 : normSqℂ (A *ᵥ y) = normSqℂ y + α ^ 2 * normSqℂ (H *ᵥ y) := by
    have hA_eq : A = 1 + (Complex.I * (((1 : ℝ) * α : ℝ) : ℂ)) • H := by
      dsimp [A, c]; simp
    rw [hA_eq]
    exact cayley_norm_identity hH α 1 (by norm_num) y
  rw [hy_next, ← hy_curr, h1, h2]

/-- **Time-Dependent Crank–Nicolson Trajectory Unitarity**:
    Across any finite sequence of time-dependent Hermitian Hamiltonians `H : ℕ → Matrix n n ℂ`
    and time half-steps `α : ℕ → ℝ`, `‖ψ K‖₂² = ‖ψ 0‖₂²` for every step `K`. -/
theorem crankNicolson_chain_preserves_norm {n : Type*} [Fintype n] [DecidableEq n]
    (H : ℕ → Matrix n n ℂ) (hH : ∀ k, (H k).IsHermitian)
    (α : ℕ → ℝ) (ψ : ℕ → n → ℂ)
    (hsteps : ∀ k, (1 + (Complex.I * (α k : ℂ)) • H k) *ᵥ ψ (k + 1) =
      (1 - (Complex.I * (α k : ℂ)) • H k) *ᵥ ψ k) (K : ℕ) :
    normSqℂ (ψ K) = normSqℂ (ψ 0) := by
  induction K with
  | zero => rfl
  | succ k ih =>
    exact (crankNicolson_preserves_norm (hH k) (α k) (ψ k) (ψ (k + 1)) (hsteps k)).trans ih

end QuantumCert
