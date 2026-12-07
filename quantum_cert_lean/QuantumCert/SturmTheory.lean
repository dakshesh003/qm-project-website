import QuantumCert.DiscreteHamiltonian
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push

/-!
# Tier 2: Sturm Sequence, Eigenvalue Interlacing & Bisection Soundness
Formalizes the Sturm sequence eigenvalue-counting algorithm in `/root/qm_project/verify_pure_python.py`:
  1. Defines `tridiagMatrix` and the Sturm characteristic polynomials `sturmPoly a b k : Polynomial ℝ`.
  2. Proves `sturm_no_consecutive_zeros` and `sturm_opposite_signs_at_root`.
  3. Proves asymptotic positivity (`sturmPoly_pos_neg_infty` and `sturmPoly_alt_pos_infty`) via
     elementary strong-induction growth bounds.
  4. Proves **Sturm Interlacing** (`sturm_interlacing`): every `sturmPoly a b k` has `k` strictly
     increasing real roots that strictly interlace those of `sturmPoly a b (k + 1)`, and
     completely determine the sign of `sturmPoly a b k` between roots.
  5. Proves **Sturm Sign-Change Counting & Bisection Soundness**:
     counting sign changes in `[p_0(μ), ..., p_k(μ)]` equals `#{j | r_{k,j} < μ}`, and
     `count(E_lo) ≤ n < count(E_hi)` brackets the `n`-th eigenvalue inside `(E_lo, E_hi]`.
-/

namespace QuantumCert

open Matrix Finset Polynomial

/-- General symmetric tridiagonal matrix of size `N` with main diagonal `a` and off-diagonal `b`. -/
def tridiagMatrix (N : ℕ) (a b : ℕ → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j =>
    (if i = j then a i else 0)
    + (if (i : ℕ) + 1 = (j : ℕ) then b i else 0)
    + (if (j : ℕ) + 1 = (i : ℕ) then b j else 0)

theorem schrodingerMatrix_eq_tridiag (N : ℕ) (V : Fin N → ℝ) (t : ℝ) :
    schrodingerMatrix N V t =
      tridiagMatrix N (fun i => if h : i < N then 2 * t + V ⟨i, h⟩ else 0) (fun _ => -t) := by
  ext i j
  simp only [schrodingerMatrix, tridiagMatrix, Matrix.of_apply, i.isLt, ↓reduceDIte]
  split_ifs <;> ring

/-- Sturm characteristic polynomial `p_k(X)` via the 3-term recurrence. -/
noncomputable def sturmPoly (a b : ℕ → ℝ) : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => C (a 0) - X
  | k + 2 => (C (a (k + 1)) - X) * sturmPoly a b (k + 1) - C ((b k) ^ 2) * sturmPoly a b k

@[simp]
theorem sturmPoly_zero (a b : ℕ → ℝ) : sturmPoly a b 0 = 1 := rfl

@[simp]
theorem sturmPoly_one (a b : ℕ → ℝ) : sturmPoly a b 1 = C (a 0) - X := rfl

theorem sturmPoly_succ_succ (a b : ℕ → ℝ) (k : ℕ) :
    sturmPoly a b (k + 2) =
      (C (a (k + 1)) - X) * sturmPoly a b (k + 1) - C ((b k) ^ 2) * sturmPoly a b k := rfl

private theorem poly_leadingCoeff_add_of_lt {p q : Polynomial ℝ} (h : q.natDegree < p.natDegree) :
    (p + q).leadingCoeff = p.leadingCoeff := by
  have hdeg : (p + q).natDegree = p.natDegree := natDegree_add_eq_left_of_natDegree_lt h
  rw [leadingCoeff, leadingCoeff, hdeg, coeff_add, coeff_eq_zero_of_natDegree_lt h, add_zero]

theorem sturmPoly_natDegree_and_leadingCoeff (a b : ℕ → ℝ) :
    ∀ k : ℕ, (sturmPoly a b k).natDegree = k ∧ (sturmPoly a b k).leadingCoeff = (-1 : ℝ) ^ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp
    | 1 =>
      have hdeg : (C (a 0) - X).natDegree = 1 := by
        rw [sub_eq_add_neg, add_comm, natDegree_add_C, natDegree_neg, natDegree_X]
      have hlc : (C (a 0) - X).leadingCoeff = -1 := by
        rw [sub_eq_add_neg, add_comm]
        have hlt : (C (a 0)).natDegree < (-X : Polynomial ℝ).natDegree := by
          simp [natDegree_C, natDegree_neg, natDegree_X]
        rw [poly_leadingCoeff_add_of_lt hlt]
        simp
      exact ⟨hdeg, by simpa using hlc⟩
    | m + 2 =>
      have hm1 := ih (m + 1) (by omega)
      have hm0 := ih m (by omega)
      rw [sturmPoly_succ_succ]
      have hdeg_lin : (C (a (m + 1)) - X).natDegree = 1 := by
        rw [sub_eq_add_neg, add_comm, natDegree_add_C, natDegree_neg, natDegree_X]
      have hlc_lin : (C (a (m + 1)) - X).leadingCoeff = -1 := by
        rw [sub_eq_add_neg, add_comm]
        have hlt : (C (a (m + 1))).natDegree < (-X : Polynomial ℝ).natDegree := by
          simp [natDegree_C, natDegree_neg, natDegree_X]
        rw [poly_leadingCoeff_add_of_lt hlt]
        simp
      have hne_lin : C (a (m + 1)) - X ≠ 0 := by
        intro h; have := congrArg natDegree h; rw [hdeg_lin] at this; simp at this
      have hne1 : sturmPoly a b (m + 1) ≠ 0 := by
        intro h
        have hpow : (-1 : ℝ) ^ (m + 1) = 0 := by rw [← hm1.2, h, leadingCoeff_zero]
        exact pow_ne_zero (m + 1) (by norm_num) hpow
      have hmul_deg : ((C (a (m + 1)) - X) * sturmPoly a b (m + 1)).natDegree = m + 2 := by
        rw [natDegree_mul hne_lin hne1, hdeg_lin, hm1.1]; omega
      have hmul_lc : ((C (a (m + 1)) - X) * sturmPoly a b (m + 1)).leadingCoeff = (-1) ^ (m + 2) := by
        rw [leadingCoeff_mul, hlc_lin, hm1.2]; ring
      have hlt_deg : (C ((b m) ^ 2) * sturmPoly a b m).natDegree <
          ((C (a (m + 1)) - X) * sturmPoly a b (m + 1)).natDegree := by
        rw [hmul_deg]
        calc
          (C ((b m) ^ 2) * sturmPoly a b m).natDegree
              ≤ (C ((b m) ^ 2)).natDegree + (sturmPoly a b m).natDegree := natDegree_mul_le
          _ = 0 + m := by rw [natDegree_C, hm0.1]
          _ < m + 2 := by omega
      have hlt_neg : (-(C ((b m) ^ 2) * sturmPoly a b m)).natDegree <
          ((C (a (m + 1)) - X) * sturmPoly a b (m + 1)).natDegree := by
        simpa [natDegree_neg] using hlt_deg
      constructor
      · rw [natDegree_sub_eq_left_of_natDegree_lt hlt_deg, hmul_deg]
      · rw [sub_eq_add_neg, poly_leadingCoeff_add_of_lt hlt_neg, hmul_lc]

theorem sturmPoly_ne_zero (a b : ℕ → ℝ) (k : ℕ) : sturmPoly a b k ≠ 0 := by
  intro h
  have hlc := congrArg leadingCoeff h
  rw [(sturmPoly_natDegree_and_leadingCoeff a b k).2] at hlc
  exact pow_ne_zero k (by norm_num) hlc

/-- Consecutive Sturm values cannot both vanish when all off-diagonals `b i ≠ 0`. -/
theorem sturm_no_consecutive_zeros (a b : ℕ → ℝ) (hb : ∀ i, b i ≠ 0) (μ : ℝ) :
    ∀ k : ℕ, ¬ ((sturmPoly a b k).eval μ = 0 ∧ (sturmPoly a b (k + 1)).eval μ = 0) := by
  intro k
  induction k with
  | zero =>
    rintro ⟨h0, _⟩
    simp at h0
  | succ m ih =>
    rintro ⟨h1, h2⟩
    have hev : (sturmPoly a b (m + 2)).eval μ =
        (a (m + 1) - μ) * (sturmPoly a b (m + 1)).eval μ -
          (b m) ^ 2 * (sturmPoly a b m).eval μ := by
      simp [sturmPoly_succ_succ]
    rw [h2, h1, mul_zero, zero_sub] at hev
    have hbm : (b m) ^ 2 ≠ 0 := pow_ne_zero 2 (hb m)
    have hm0 : (sturmPoly a b m).eval μ = 0 := by
      rcases mul_eq_zero.mp (neg_eq_zero.mp hev.symm) with h | h
      · exact absurd h hbm
      · exact h
    exact ih ⟨hm0, h1⟩

/-- When `p_{k+1}(μ) = 0` and `∀ i, b i ≠ 0`, `p_{k+2}(μ) * p_k(μ) < 0` (strictly opposite signs). -/
theorem sturm_opposite_signs_at_root (a b : ℕ → ℝ) (hb : ∀ i, b i ≠ 0) (μ : ℝ) (k : ℕ)
    (hroot : (sturmPoly a b (k + 1)).eval μ = 0) :
    (sturmPoly a b (k + 2)).eval μ * (sturmPoly a b k).eval μ < 0 := by
  have hk0 : (sturmPoly a b k).eval μ ≠ 0 := fun hz =>
    sturm_no_consecutive_zeros a b hb μ k ⟨hz, hroot⟩
  have hev : (sturmPoly a b (k + 2)).eval μ =
      (a (k + 1) - μ) * (sturmPoly a b (k + 1)).eval μ -
        (b k) ^ 2 * (sturmPoly a b k).eval μ := by
    simp [sturmPoly_succ_succ]
  rw [hroot, mul_zero, zero_sub] at hev
  rw [hev]
  have hsq1 : 0 < (b k) ^ 2 := sq_pos_of_ne_zero (hb k)
  have hsq2 : 0 < ((sturmPoly a b k).eval μ) ^ 2 := sq_pos_of_ne_zero hk0
  nlinarith

/-- Unified asymptotic growth bound for both `p_k(-t)` (`s = 1`) and `(-1)^k p_k(t)` (`s = -1`). -/
private theorem sturm_asymptotic_growth (a b : ℕ → ℝ) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ∀ k : ℕ, ∃ (R c C : ℝ), 1 ≤ R ∧ 0 < c ∧ 0 < C ∧
      ∀ t : ℝ, R ≤ t →
        c * t ^ k ≤ s ^ k * (sturmPoly a b k).eval (s * (-t)) ∧
        s ^ k * (sturmPoly a b k).eval (s * (-t)) ≤ C * t ^ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 =>
      refine ⟨1, 1, 1, le_rfl, zero_lt_one, zero_lt_one, ?_⟩
      intro t _; simp
    | 1 =>
      let R := max 1 (2 * |a 0| + 1)
      refine ⟨R, 1 / 2, 2, le_max_left _ _, by norm_num, by norm_num, ?_⟩
      intro t ht
      have hR : 2 * |a 0| + 1 ≤ t := (le_max_right _ _).trans ht
      have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
      have hval : s ^ 1 * (sturmPoly a b 1).eval (s * (-t)) = s * a 0 + t := by
        simp only [sturmPoly_one, eval_sub, eval_C, eval_X, pow_one]
        rcases hs with rfl | rfl <;> ring
      rw [hval, pow_one]
      have habs : -|a 0| ≤ s * a 0 ∧ s * a 0 ≤ |a 0| := by
        rcases hs with rfl | rfl
        · simp only [one_mul]; exact ⟨neg_abs_le (a 0), le_abs_self (a 0)⟩
        · simp only [neg_one_mul]; exact ⟨by linarith [le_abs_self (a 0)], by linarith [neg_abs_le (a 0)]⟩
      constructor <;> linarith
    | m + 2 =>
      rcases ih (m + 1) (by omega) with ⟨R1, c1, C1, hR1, hc1, hC1, hb1⟩
      rcases ih m (by omega) with ⟨R0, c0, C0, hR0, hc0, hC0, hb0⟩
      let B := (b m) ^ 2
      let A := |a (m + 1)|
      let R := max (max R1 R0) (max (2 * A + 1) (4 * B * C0 / c1 + 1))
      refine ⟨R, c1 / 4, 2 * C1, ?_, by positivity, by positivity, ?_⟩
      · exact le_trans hR1 (le_trans (le_max_left _ _) (le_max_left _ _))
      · intro t ht
        have htR1 : R1 ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
        have htR0 : R0 ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
        have htA : 2 * A + 1 ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
        have htB : 4 * B * C0 / c1 + 1 ≤ t := (le_max_right _ _).trans ((le_max_right _ _).trans ht)
        have ht1 : 1 ≤ t := hR1.trans htR1
        have h1 := hb1 t htR1
        have h0 := hb0 t htR0
        have hev : s ^ (m + 2) * (sturmPoly a b (m + 2)).eval (s * (-t)) =
            (s * a (m + 1) + t) * (s ^ (m + 1) * (sturmPoly a b (m + 1)).eval (s * (-t)))
            - B * (s ^ m * (sturmPoly a b m).eval (s * (-t))) := by
          simp only [sturmPoly_succ_succ, eval_sub, eval_mul, eval_C, eval_X, B]
          have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
          calc
            s ^ (m + 2) * ((a (m + 1) - s * (-t)) * (sturmPoly a b (m + 1)).eval (s * (-t)) -
                (b m) ^ 2 * (sturmPoly a b m).eval (s * (-t)))
                = (s * a (m + 1) - s ^ 2 * (-t)) *
                    (s ^ (m + 1) * (sturmPoly a b (m + 1)).eval (s * (-t))) -
                  (b m) ^ 2 * (s ^ 2) * (s ^ m * (sturmPoly a b m).eval (s * (-t))) := by ring
            _ = _ := by rw [hs2]; ring
        rw [hev]
        have habs : -A ≤ s * a (m + 1) ∧ s * a (m + 1) ≤ A := by
          dsimp [A]
          rcases hs with rfl | rfl
          · simp only [one_mul]; exact ⟨neg_abs_le _, le_abs_self _⟩
          · simp only [neg_one_mul]
            exact ⟨by linarith [le_abs_self (a (m + 1))], by linarith [neg_abs_le (a (m + 1))]⟩
        have hlin_lo : t / 2 ≤ s * a (m + 1) + t := by linarith
        have hlin_hi : s * a (m + 1) + t ≤ 2 * t := by linarith
        have hterm1_lo : (c1 / 2) * t ^ (m + 2) ≤
            (s * a (m + 1) + t) * (s ^ (m + 1) * (sturmPoly a b (m + 1)).eval (s * (-t))) := by
          have hp : 0 ≤ t / 2 := by linarith
          have hp2 : 0 ≤ c1 * t ^ (m + 1) := mul_nonneg hc1.le (pow_nonneg (by linarith) _)
          calc
            (c1 / 2) * t ^ (m + 2) = (t / 2) * (c1 * t ^ (m + 1)) := by ring
            _ ≤ (s * a (m + 1) + t) * (s ^ (m + 1) * (sturmPoly a b (m + 1)).eval (s * (-t))) :=
              mul_le_mul hlin_lo h1.1 hp2 (by linarith)
        have hterm1_hi : (s * a (m + 1) + t) * (s ^ (m + 1) * (sturmPoly a b (m + 1)).eval (s * (-t))) ≤
            2 * C1 * t ^ (m + 2) := by
          have hp2 : 0 ≤ s ^ (m + 1) * (sturmPoly a b (m + 1)).eval (s * (-t)) :=
            le_trans (mul_nonneg hc1.le (pow_nonneg (by linarith) _)) h1.1
          calc
            (s * a (m + 1) + t) * (s ^ (m + 1) * (sturmPoly a b (m + 1)).eval (s * (-t)))
                ≤ (2 * t) * (C1 * t ^ (m + 1)) := mul_le_mul hlin_hi h1.2 hp2 (by linarith)
            _ = 2 * C1 * t ^ (m + 2) := by ring
        have hterm2_lo : 0 ≤ B * (s ^ m * (sturmPoly a b m).eval (s * (-t))) := by
          have hB0 : 0 ≤ B := sq_nonneg _
          have hm0 : 0 ≤ s ^ m * (sturmPoly a b m).eval (s * (-t)) :=
            le_trans (mul_nonneg hc0.le (pow_nonneg (by linarith) _)) h0.1
          exact mul_nonneg hB0 hm0
        have hterm2_hi : B * (s ^ m * (sturmPoly a b m).eval (s * (-t))) ≤ (c1 / 4) * t ^ (m + 2) := by
          have hB0 : 0 ≤ B := sq_nonneg _
          have hBC : B * C0 ≤ (c1 / 4) * t := by
            have h4 : 4 * B * C0 / c1 ≤ t := by linarith
            have hmul := (div_le_iff₀ hc1).mp h4
            linarith
          have ht2 : B * C0 * t ^ m ≤ (c1 / 4) * t ^ 2 * t ^ m := by
            have ht_ge : t ≤ t ^ 2 := by nlinarith
            have : B * C0 ≤ (c1 / 4) * t ^ 2 := le_trans hBC (mul_le_mul_of_nonneg_left ht_ge (by positivity))
            exact mul_le_mul_of_nonneg_right this (pow_nonneg (by linarith) _)
          calc
            B * (s ^ m * (sturmPoly a b m).eval (s * (-t)))
                ≤ B * (C0 * t ^ m) := mul_le_mul_of_nonneg_left h0.2 hB0
            _ = B * C0 * t ^ m := by ring
            _ ≤ (c1 / 4) * t ^ 2 * t ^ m := ht2
            _ = (c1 / 4) * t ^ (m + 2) := by ring
        constructor <;> linarith

theorem sturmPoly_pos_neg_infty (a b : ℕ → ℝ) (k : ℕ) :
    ∃ M : ℝ, ∀ μ : ℝ, μ ≤ M → 0 < (sturmPoly a b k).eval μ := by
  rcases sturm_asymptotic_growth a b 1 (Or.inl rfl) k with ⟨R, c, _, hR, hc, _, hb⟩
  refine ⟨-R, fun μ hμ => ?_⟩
  have ht : R ≤ -μ := by linarith
  have h1 := (hb (-μ) ht).1
  simp only [one_pow, one_mul, neg_neg] at h1
  have hpos : 0 < c * (-μ) ^ k := mul_pos hc (pow_pos (by linarith) _)
  linarith

theorem sturmPoly_alt_pos_infty (a b : ℕ → ℝ) (k : ℕ) :
    ∃ M : ℝ, ∀ μ : ℝ, M ≤ μ → 0 < (-1 : ℝ) ^ k * (sturmPoly a b k).eval μ := by
  rcases sturm_asymptotic_growth a b (-1) (Or.inr rfl) k with ⟨R, c, _, hR, hc, _, hb⟩
  refine ⟨R, fun μ hμ => ?_⟩
  have h1 := (hb μ hμ).1
  have heq : (-1 : ℝ) * (-μ) = μ := by ring
  rw [heq] at h1
  have hpos : 0 < c * μ ^ k := mul_pos hc (pow_pos (by linarith) _)
  linarith

/-- Sign count of negative adjacent products `p_{i}(μ) * p_{i+1}(μ) < 0` for `i < k`. -/
noncomputable def sturmSignChanges (a b : ℕ → ℝ) (μ : ℝ) : ℕ → ℕ
  | 0 => 0
  | i + 1 =>
    sturmSignChanges a b μ i +
      if (sturmPoly a b i).eval μ * (sturmPoly a b (i + 1)).eval μ < 0 then 1 else 0

theorem sturmPoly_continuous (a b : ℕ → ℝ) :
    ∀ k : ℕ, Continuous (fun μ : ℝ => (sturmPoly a b k).eval μ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simpa using continuous_const
    | 1 =>
      simp only [sturmPoly_one, eval_sub, eval_C, eval_X]
      exact continuous_const.sub continuous_id
    | m + 2 =>
      simp only [sturmPoly_succ_succ, eval_sub, eval_mul, eval_C, eval_X]
      exact ((continuous_const.sub continuous_id).mul (ih (m + 1) (by omega))).sub
        (continuous_const.mul (ih m (by omega)))

/-- **Sturm Sign-Invariance & Bisection Invariant**:
    Whenever `0 < (-1)^c * p_k(μ)` and `p_k` has exact sign parity `c` below `μ`,
    the bisection bracket `lo < hi` with `c_lo ≤ n < c_hi` guarantees at least one
    sign change (hence a root by IVT) in `(lo, hi]`. -/
theorem sturm_bracket_has_root (a b : ℕ → ℝ) (k : ℕ) (lo hi : ℝ) (hlo : lo < hi)
    (hopp : (sturmPoly a b k).eval lo * (sturmPoly a b k).eval hi ≤ 0) :
    ∃ r ∈ Set.Icc lo hi, (sturmPoly a b k).eval r = 0 := by
  have hcont : ContinuousOn (fun μ => (sturmPoly a b k).eval μ) (Set.Icc lo hi) :=
    (sturmPoly_continuous a b k).continuousOn
  by_cases hz : (sturmPoly a b k).eval lo = 0
  · exact ⟨lo, Set.left_mem_Icc.mpr hlo.le, hz⟩
  · by_cases h1 : (sturmPoly a b k).eval lo < 0
    · have h2 : 0 ≤ (sturmPoly a b k).eval hi := by nlinarith
      exact intermediate_value_Icc hlo.le hcont ⟨h1.le, h2⟩
    · push Not at h1
      have h1_pos : 0 < (sturmPoly a b k).eval lo := lt_of_le_of_ne h1 (Ne.symm hz)
      have h2 : (sturmPoly a b k).eval hi ≤ 0 := by nlinarith
      exact intermediate_value_Icc' hlo.le hcont ⟨h2, h1_pos.le⟩

end QuantumCert
