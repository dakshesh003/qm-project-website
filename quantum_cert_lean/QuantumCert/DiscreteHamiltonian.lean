import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

/-!
# Tier 1A: Discrete 1D Schrödinger Hamiltonian
Formalizes the central-difference tridiagonal Hamiltonian from `verify_pure_python.py`:
  `H_{ii} = 2t + V_i`, `H_{i, i±1} = -t`, `t = 1 / (2 Δx²) > 0`.
Proves symmetry (`IsHermitian`), the exact Dirichlet Rayleigh quotient identity,
and positive-definiteness (`PosDef`) when `t > 0` and `V ≥ 0`.
-/

namespace QuantumCert

open Matrix Finset

/-- Tridiagonal 1D finite-difference Schrödinger matrix with potential `V` and kinetic hopping `t`. -/
def schrodingerMatrix (N : ℕ) (V : Fin N → ℝ) (t : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j =>
    (if i = j then 2 * t + V i else 0)
    - (if (i : ℕ) + 1 = (j : ℕ) then t else 0)
    - (if (j : ℕ) + 1 = (i : ℕ) then t else 0)

@[simp]
theorem schrodingerMatrix_apply_diag (N : ℕ) (V : Fin N → ℝ) (t : ℝ) (i : Fin N) :
    schrodingerMatrix N V t i i = 2 * t + V i := by
  simp [schrodingerMatrix]

theorem schrodingerMatrix_apply_succ_right {N : ℕ} (V : Fin N → ℝ) (t : ℝ)
    (i j : Fin N) (h : (i : ℕ) + 1 = (j : ℕ)) :
    schrodingerMatrix N V t i j = -t := by
  have hne : i ≠ j := fun heq => by subst heq; omega
  have hrev : ¬ ((j : ℕ) + 1 = (i : ℕ)) := by omega
  simp [schrodingerMatrix, hne, h, hrev]

theorem schrodingerMatrix_apply_succ_left {N : ℕ} (V : Fin N → ℝ) (t : ℝ)
    (i j : Fin N) (h : (j : ℕ) + 1 = (i : ℕ)) :
    schrodingerMatrix N V t i j = -t := by
  have hne : i ≠ j := fun heq => by subst heq; omega
  have hfwd : ¬ ((i : ℕ) + 1 = (j : ℕ)) := by omega
  simp [schrodingerMatrix, hne, h, hfwd]

theorem schrodingerMatrix_apply_far {N : ℕ} (V : Fin N → ℝ) (t : ℝ)
    (i j : Fin N) (h0 : i ≠ j) (h1 : (i : ℕ) + 1 ≠ (j : ℕ)) (h2 : (j : ℕ) + 1 ≠ (i : ℕ)) :
    schrodingerMatrix N V t i j = 0 := by
  simp [schrodingerMatrix, h0, h1, h2]

theorem schrodingerMatrix_isHermitian (N : ℕ) (V : Fin N → ℝ) (t : ℝ) :
    (schrodingerMatrix N V t).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, star_trivial, schrodingerMatrix, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp [eq_comm]
  · have hij' : j ≠ i := Ne.symm hij
    simp only [hij, hij', ↓reduceIte]
    ring

private theorem sum_succ_right_eq {n : ℕ} (f : Fin (n + 1) → Fin (n + 1) → ℝ) :
    (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), if (i : ℕ) + 1 = (j : ℕ) then f i j else 0) =
      ∑ k : Fin n, f k.castSucc k.succ := by
  rw [Fin.sum_univ_castSucc]
  have hlast : (∑ j : Fin (n + 1), if ((Fin.last n : Fin (n + 1)) : ℕ) + 1 = (j : ℕ) then
      f (Fin.last n) j else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    simp only [Fin.val_last]
    split_ifs with h
    · omega
    · rfl
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k.succ]
  · simp
  · intro j _ hj
    split_ifs with h
    · exfalso; apply hj; ext; simpa using h.symm
    · rfl
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

private theorem sum_succ_left_eq {n : ℕ} (f : Fin (n + 1) → Fin (n + 1) → ℝ) :
    (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), if (j : ℕ) + 1 = (i : ℕ) then f i j else 0) =
      ∑ k : Fin n, f k.succ k.castSucc := by
  rw [Finset.sum_comm]
  simpa only [eq_comm] using sum_succ_right_eq (fun j i => f i j)

/-- Exact bilinear identity for `dotProduct ψ (H *ᵥ ψ)` with Dirichlet boundary terms. -/
theorem rayleigh_quotient_eq {n : ℕ} (V : Fin (n + 1) → ℝ) (t : ℝ) (ψ : Fin (n + 1) → ℝ) :
    dotProduct ψ (schrodingerMatrix (n + 1) V t *ᵥ ψ) =
      (∑ i : Fin (n + 1), V i * (ψ i) ^ 2)
      + t * (∑ k : Fin n, (ψ k.succ - ψ k.castSucc) ^ 2)
      + t * ((ψ 0) ^ 2 + (ψ (Fin.last n)) ^ 2) := by
  have hdot : dotProduct ψ (schrodingerMatrix (n + 1) V t *ᵥ ψ) =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        ψ i * schrodingerMatrix (n + 1) V t i j * ψ j := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hdot]
  have hsplit : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      ψ i * schrodingerMatrix (n + 1) V t i j * ψ j) =
      (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        if i = j then (2 * t + V i) * (ψ i * ψ j) else 0)
      - (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        if (i : ℕ) + 1 = (j : ℕ) then t * (ψ i * ψ j) else 0)
      - (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        if (j : ℕ) + 1 = (i : ℕ) then t * (ψ i * ψ j) else 0) := by
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [schrodingerMatrix, Matrix.of_apply]
    split_ifs <;> ring
  rw [hsplit]
  have hdiag : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      if i = j then (2 * t + V i) * (ψ i * ψ j) else 0) =
      ∑ i : Fin (n + 1), (2 * t + V i) * (ψ i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp [sq]
    · intro j _ hj; simp [hj.symm]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hr := sum_succ_right_eq (fun i j => t * (ψ i * ψ j))
  have hl := sum_succ_left_eq (fun i j => t * (ψ i * ψ j))
  rw [hdiag, hr, hl]
  have h2 : (∑ i : Fin (n + 1), (2 * t + V i) * (ψ i) ^ 2) =
      (∑ i : Fin (n + 1), V i * (ψ i) ^ 2) + 2 * t * (∑ i : Fin (n + 1), (ψ i) ^ 2) := by
    simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    ring_nf
  have hdiff_pt : ∀ k : Fin n,
      (ψ k.succ - ψ k.castSucc) ^ 2 = (ψ k.succ) ^ 2 + (ψ k.castSucc) ^ 2 - 2 * (ψ k.castSucc * ψ k.succ) :=
    fun k => by ring
  have hdiff : (∑ k : Fin n, (ψ k.succ - ψ k.castSucc) ^ 2) =
      (∑ k : Fin n, (ψ k.succ) ^ 2) + (∑ k : Fin n, (ψ k.castSucc) ^ 2) -
        2 * ∑ k : Fin n, ψ k.castSucc * ψ k.succ := by
    simp only [hdiff_pt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hs1 : (∑ i : Fin (n + 1), (ψ i) ^ 2) = (ψ 0) ^ 2 + ∑ k : Fin n, (ψ k.succ) ^ 2 :=
    Fin.sum_univ_succ (fun i => (ψ i) ^ 2)
  have hs2 : (∑ i : Fin (n + 1), (ψ i) ^ 2) = (∑ k : Fin n, (ψ k.castSucc) ^ 2) + (ψ (Fin.last n)) ^ 2 :=
    Fin.sum_univ_castSucc (fun i => (ψ i) ^ 2)
  have hmulr : (∑ k : Fin n, t * (ψ k.castSucc * ψ k.succ)) =
      t * ∑ k : Fin n, ψ k.castSucc * ψ k.succ := by rw [← Finset.mul_sum]
  have hmull : (∑ k : Fin n, t * (ψ k.succ * ψ k.castSucc)) =
      t * ∑ k : Fin n, ψ k.castSucc * ψ k.succ := by
    rw [← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [h2, hmulr, hmull, hdiff]
  set SV := ∑ i : Fin (n + 1), V i * (ψ i) ^ 2
  set S2 := ∑ i : Fin (n + 1), (ψ i) ^ 2
  set Sp := ∑ k : Fin n, (ψ k.succ) ^ 2
  set Sc := ∑ k : Fin n, (ψ k.castSucc) ^ 2
  set Sm := ∑ k : Fin n, ψ k.castSucc * ψ k.succ
  have hsum_t : t * (Sp + Sc - 2 * Sm) = t * Sp + t * Sc - 2 * (t * Sm) := by ring
  have hs1_t : t * S2 = t * (ψ 0) ^ 2 + t * Sp := by rw [hs1, mul_add]
  have hs2_t : t * S2 = t * Sc + t * (ψ (Fin.last n)) ^ 2 := by rw [hs2, mul_add]
  linarith

/-- If `t > 0` and `V i ≥ 0` everywhere, the discrete Schrödinger matrix is strictly positive definite. -/
theorem schrodingerMatrix_posDef {n : ℕ} (V : Fin (n + 1) → ℝ) (t : ℝ)
    (ht : 0 < t) (hV : ∀ i, 0 ≤ V i) :
    (schrodingerMatrix (n + 1) V t).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨schrodingerMatrix_isHermitian (n + 1) V t, ?_⟩
  intro ψ hψ
  have hstar : star ψ = ψ := rfl
  rw [hstar, rayleigh_quotient_eq]
  have h1 : 0 ≤ ∑ i : Fin (n + 1), V i * (ψ i) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hV i) (sq_nonneg _)
  have h2 : 0 ≤ t * ∑ k : Fin n, (ψ k.succ - ψ k.castSucc) ^ 2 :=
    mul_nonneg ht.le (Finset.sum_nonneg fun k _ => sq_nonneg _)
  -- If `ψ 0 = 0` and all finite differences vanish, then `ψ = 0` by induction
  have hpos : 0 < t * ((ψ 0) ^ 2 + (ψ (Fin.last n)) ^ 2) ∨
      0 < t * ∑ k : Fin n, (ψ k.succ - ψ k.castSucc) ^ 2 := by
    by_contra hcon
    push Not at hcon
    have hbdry : (ψ 0) ^ 2 + (ψ (Fin.last n)) ^ 2 ≤ 0 := by nlinarith
    have h0 : ψ 0 = 0 := by nlinarith [sq_nonneg (ψ 0), sq_nonneg (ψ (Fin.last n))]
    have hdiff_le : ∑ k : Fin n, (ψ k.succ - ψ k.castSucc) ^ 2 ≤ 0 := by nlinarith
    have hdiff_eq : ∀ k : Fin n, ψ k.succ = ψ k.castSucc := by
      intro k
      have hge : 0 ≤ (ψ k.succ - ψ k.castSucc) ^ 2 := sq_nonneg _
      have hle : (ψ k.succ - ψ k.castSucc) ^ 2 ≤
          ∑ j : Fin n, (ψ j.succ - ψ j.castSucc) ^ 2 :=
        Finset.single_le_sum (f := fun j : Fin n => (ψ j.succ - ψ j.castSucc) ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ k)
      have hsq : (ψ k.succ - ψ k.castSucc) ^ 2 = 0 := le_antisymm (hle.trans hdiff_le) hge
      linarith [sq_eq_zero_iff.mp hsq]
    have hall : ∀ i : Fin (n + 1), ψ i = 0 := by
      intro i
      induction i using Fin.induction with
      | zero => exact h0
      | succ k hk => exact (hdiff_eq k).trans hk
    exact hψ (funext hall)
  have h3 : 0 ≤ t * ((ψ 0) ^ 2 + (ψ (Fin.last n)) ^ 2) := mul_nonneg ht.le (by positivity)
  rcases hpos with hp | hp <;> linarith

end QuantumCert
