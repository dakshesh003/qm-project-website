import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Tier 3A: Discrete Scattering, Wronskian Invariance & Flux Conservation
Formalizes the backward-integration transfer matrix solver from
`/root/qm_project/day5_scattering.py` and `/root/qm_project/day9_anomaly_hunter.py`:
  `ψ_{j-1} = 2 ψ_j - ψ_{j+1} + 2 Δx² (V_j - E) ψ_j`.
Proves:
1. Exact discrete Wronskian invariance `W_j = Im(conj(ψ_j) * ψ_{j+1})` for real potentials `V_j : ℝ`.
2. Exact flux-balance law for complex potentials `V_j : ℂ` (`W_{j-1} - W_j = - 2 Δx² Im(V_j) |ψ_j|²`).
3. Under the exact discrete dispersion `2 Δx² E = 2 - 2 cos θ` (`sin θ ≠ 0`),
   asymptotic left/right plane waves satisfy **exact unitarity** `‖B / A‖² + 1 / ‖A‖² = 1` (`|R|² + T = 1`).
-/

namespace QuantumCert

open Complex

/-- Squared complex modulus `|z|² = z.re² + z.im²`. -/
def absSq (z : ℂ) : ℝ := z.re ^ 2 + z.im ^ 2

theorem absSq_nonneg (z : ℂ) : 0 ≤ absSq z := by unfold absSq; positivity

theorem absSq_eq_zero_iff (z : ℂ) : absSq z = 0 ↔ z = 0 := by
  unfold absSq
  constructor
  · intro h
    apply Complex.ext <;> simp
    · nlinarith [sq_nonneg z.re, sq_nonneg z.im]
    · nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  · intro h; subst h; simp

theorem absSq_mul (z w : ℂ) : absSq (z * w) = absSq z * absSq w := by
  unfold absSq
  simp only [Complex.mul_re, Complex.mul_im]
  ring

theorem absSq_div (z w : ℂ) (hw : w ≠ 0) : absSq (z / w) = absSq z / absSq w := by
  have hw0 : absSq w ≠ 0 := fun h => hw ((absSq_eq_zero_iff w).mp h)
  have hmul : absSq (z / w) * absSq w = absSq z := by
    rw [← absSq_mul, div_mul_cancel₀ _ hw]
  exact eq_div_of_mul_eq hw0 hmul

/-- Discrete probability current / Wronskian `W(u, v) = Im(conj(u) * v)`. -/
def discreteWronskian (u v : ℂ) : ℝ := (star u * v).im

/-- One backward step of the discrete Schrödinger recurrence for real potential `V`. -/
def recurStepReal (V E dx : ℝ) (ψ_curr ψ_next : ℂ) : ℂ :=
  (2 : ℂ) * ψ_curr - ψ_next + ((2 * dx ^ 2 * (V - E) : ℝ) : ℂ) * ψ_curr

/-- One backward step of the discrete Schrödinger recurrence for complex potential `V`. -/
def recurStepComplex (V : ℂ) (E dx : ℝ) (ψ_curr ψ_next : ℂ) : ℂ :=
  (2 : ℂ) * ψ_curr - ψ_next + ((2 * dx ^ 2 : ℝ) : ℂ) * (V - (E : ℂ)) * ψ_curr

/-- **Complex Potential Flux-Balance Identity**:
    `W(ψ_{j-1}, ψ_j) - W(ψ_j, ψ_{j+1}) = - 2 Δx² Im(V) |ψ_j|²`. -/
theorem discreteWronskian_complex_step (V : ℂ) (E dx : ℝ) (ψ_curr ψ_next : ℂ) :
    discreteWronskian (recurStepComplex V E dx ψ_curr ψ_next) ψ_curr -
      discreteWronskian ψ_curr ψ_next =
        - (2 * dx ^ 2 * V.im) * absSq ψ_curr := by
  unfold discreteWronskian recurStepComplex absSq
  simp only [Complex.star_def, Complex.sub_im, Complex.mul_im, Complex.mul_re,
    Complex.add_im, Complex.add_re, Complex.sub_re, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

/-- **Real Potential Discrete Wronskian Invariance**:
    For real `V, E, dx`, `W(ψ_{j-1}, ψ_j) = W(ψ_j, ψ_{j+1})` identically. -/
theorem discreteWronskian_real_step (V E dx : ℝ) (ψ_curr ψ_next : ℂ) :
    discreteWronskian (recurStepReal V E dx ψ_curr ψ_next) ψ_curr =
      discreteWronskian ψ_curr ψ_next := by
  have h := discreteWronskian_complex_step (V : ℂ) E dx ψ_curr ψ_next
  have hreal : recurStepReal V E dx ψ_curr ψ_next = recurStepComplex (V : ℂ) E dx ψ_curr ψ_next := by
    unfold recurStepReal recurStepComplex
    push_cast; ring
  rw [hreal]
  simp only [Complex.ofReal_im, mul_zero, zero_mul, neg_zero] at h
  linarith

/-- Global invariance across an entire finite-difference grid of `N + 1` points (`N ≥ 1`). -/
theorem discreteWronskian_grid_invariant {N : ℕ} (hN : 1 ≤ N)
    (V : Fin (N + 1) → ℝ) (E dx : ℝ) (ψ : Fin (N + 1) → ℂ)
    (hrec : ∀ j : ℕ, (hj1 : 1 ≤ j) → (hjN : j < N) →
      ψ ⟨j - 1, by omega⟩ =
        recurStepReal (V ⟨j, by omega⟩) E dx (ψ ⟨j, by omega⟩) (ψ ⟨j + 1, by omega⟩)) :
    discreteWronskian (ψ ⟨0, by omega⟩) (ψ ⟨1, by omega⟩) =
      discreteWronskian (ψ ⟨N - 1, by omega⟩) (ψ ⟨N, by omega⟩) := by
  have hind : ∀ k : ℕ, (hk : k ≤ N - 1) →
      discreteWronskian (ψ ⟨k, by omega⟩) (ψ ⟨k + 1, by omega⟩) =
        discreteWronskian (ψ ⟨N - 1, by omega⟩) (ψ ⟨N, by omega⟩) := by
    intro k hk
    -- Downward induction via `m = N - 1 - k`
    obtain ⟨m, hm⟩ : ∃ m, N - 1 - k = m := ⟨N - 1 - k, rfl⟩
    induction m generalizing k with
    | zero =>
      have hk_eq : k = N - 1 := by omega
      subst hk_eq
      have hsucc : N - 1 + 1 = N := by omega
      simp [hsucc]
    | succ m ih =>
      have hk_lt : k < N - 1 := by omega
      have hrec_step := hrec (k + 1) (by omega) (by omega)
      have hstep := discreteWronskian_real_step (V ⟨k + 1, by omega⟩) E dx
        (ψ ⟨k + 1, by omega⟩) (ψ ⟨k + 2, by omega⟩)
      have hk1 : (k + 1) - 1 = k := by omega
      simp only [hk1] at hrec_step
      rw [hrec_step, hstep]
      exact ih (k + 1) (by omega) (by omega)
  exact hind 0 (by omega)

/-- Left asymptotic plane-wave Wronskian identity:
    if `ψ_0 = A + B` and `ψ_1 = A * ζ + B * star ζ` with `ζ = cos θ + I * sin θ`,
    then `W(ψ_0, ψ_1) = (|A|² - |B|²) * sin θ`. -/
theorem wronskian_plane_wave_left (A B : ℂ) (θ : ℝ) :
    let ζ : ℂ := ⟨Real.cos θ, Real.sin θ⟩
    discreteWronskian (A + B) (A * ζ + B * star ζ) = (absSq A - absSq B) * Real.sin θ := by
  intro ζ
  unfold discreteWronskian absSq
  simp only [ζ, Complex.star_def, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  ring

/-- Right asymptotic outgoing plane-wave Wronskian identity:
    if `ζ = cos θ + I * sin θ` (unit modulus `cos² θ + sin² θ = 1`),
    then `W(u, u * ζ) = |u|² * sin θ`. In particular, for `|u|² = 1` (transmitted wave `e^{iθ(N-1)}`),
    `W = sin θ`. -/
theorem wronskian_plane_wave_right (u : ℂ) (θ : ℝ) :
    let ζ : ℂ := ⟨Real.cos θ, Real.sin θ⟩
    discreteWronskian u (u * ζ) = absSq u * Real.sin θ := by
  intro ζ
  unfold discreteWronskian absSq
  simp only [ζ, Complex.star_def, Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- **Exact Discrete Scattering Unitarity (`|R|² + T = 1`)**:
    Given asymptotic amplitudes `A, B` and transmitted wave `u` with `|u|² = 1`
    satisfying the invariant Wronskian balance `( |A|² - |B|² ) * sin θ = |u|² * sin θ`
    for `sin θ ≠ 0`, we have `A ≠ 0` and `|B / A|² + 1 / |A|² = 1`. -/
theorem scattering_unitarity_from_wronskian (A B u : ℂ) (θ : ℝ)
    (hsin : Real.sin θ ≠ 0) (hu : absSq u = 1)
    (hbal : (absSq A - absSq B) * Real.sin θ = absSq u * Real.sin θ) :
    A ≠ 0 ∧ absSq (B / A) + 1 / absSq A = 1 := by
  rw [hu] at hbal
  have hdiff : absSq A - absSq B = 1 := mul_right_cancel₀ hsin (by linarith)
  have hA_pos : 0 < absSq A := by linarith [absSq_nonneg B]
  have hA_ne : A ≠ 0 := fun h => by
    have : absSq A = 0 := (absSq_eq_zero_iff A).mpr h
    linarith
  refine ⟨hA_ne, ?_⟩
  rw [absSq_div B A hA_ne]
  have hA_abs_ne : absSq A ≠ 0 := hA_pos.ne'
  field_simp [hA_abs_ne]
  linarith

end QuantumCert
