import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/-!
# Tier 4A: Variational WKB Geometry & Turning-Point Concave Envelope Theorem
Formally certifies Section 3.3 of `/root/qm_project/paper/main.tex` and
`/root/qm_project/paper/area_normalized_study.py`:
Among all non-negative barriers `V : Fin m → ℝ` (`V i ≥ 0`) with fixed discrete area
`∑ i, V i = m * Vbar` satisfying `Vbar ≥ 2 * E` (which holds in `area_normalized_study.py`
where `E = 1.0`, `Vbar = 5.0 ≥ 2.0`), the uniform rectangular barrier `fun _ : Fin m => Vbar`
strictly maximizes the discrete WKB Gamow functional:
  `gamowDisc V E dx = √2 * dx * ∑ i, √(max (V i - E) 0)`.
Includes both Theorem A (core classically forbidden regime `V i ≥ E`) and
Theorem B (turning-point concave-envelope regime `V i ≥ 0`, allowing tails below `E`).
-/

namespace QuantumCert

open Finset

/-- Discrete WKB Gamow functional matching `gamow_exponent` in `area_normalized_study.py`. -/
noncomputable def gamowDisc {m : ℕ} (V : Fin m → ℝ) (E dx : ℝ) : ℝ :=
  Real.sqrt 2 * dx * ∑ i : Fin m, Real.sqrt (max (V i - E) 0)

/-- Upper concave envelope `ĝ_E(u)` of `u ↦ √(max (u - E) 0)` on `[0, ∞)`. -/
noncomputable def wkbEnvelope (E u : ℝ) : ℝ :=
  if u ≤ 2 * E then u / (2 * Real.sqrt E) else Real.sqrt (u - E)

/-- For all `E > 0` and `u ≥ 0`, `√(max (u - E) 0) ≤ wkbEnvelope E u`. -/
theorem sqrt_sub_le_wkbEnvelope {E u : ℝ} (hE : 0 < E) (hu : 0 ≤ u) :
    Real.sqrt (max (u - E) 0) ≤ wkbEnvelope E u := by
  unfold wkbEnvelope
  split_ifs with h2
  · by_cases h1 : u ≤ E
    · have hmax : max (u - E) 0 = 0 := max_eq_right (by linarith)
      rw [hmax, Real.sqrt_zero]
      positivity
    · push Not at h1
      have hmax : max (u - E) 0 = u - E := max_eq_left (by linarith)
      rw [hmax]
      have hsq : u - E ≤ (u / (2 * Real.sqrt E)) ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt hE.le]
        have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
        rw [h4]
        have hpos : 0 < 4 * E := by positivity
        rw [le_div_iff₀ hpos]
        nlinarith [sq_nonneg (u - 2 * E)]
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  · push Not at h2
    have hmax : max (u - E) 0 = u - E := max_eq_left (by linarith)
    rw [hmax]

/-- Tangent-line majorant for `wkbEnvelope E u` at any `Vbar ≥ 2 * E` (`E > 0`, `u ≥ 0`). -/
theorem wkbEnvelope_le_tangent {E Vbar u : ℝ} (hE : 0 < E) (hVbar : 2 * E ≤ Vbar) (hu : 0 ≤ u) :
    wkbEnvelope E u ≤
      Real.sqrt (Vbar - E) + (u - Vbar) / (2 * Real.sqrt (Vbar - E)) := by
  have hVE_pos : 0 < Vbar - E := by linarith
  have hsq_pos : 0 < Real.sqrt (Vbar - E) := Real.sqrt_pos.mpr hVE_pos
  have hconc : ∀ w : ℝ, E ≤ w →
      Real.sqrt (w - E) ≤ Real.sqrt (Vbar - E) + (w - Vbar) / (2 * Real.sqrt (Vbar - E)) := by
    intro w hw
    have h2 : 2 * Real.sqrt (Vbar - E) * Real.sqrt (w - E) ≤ (Vbar - E) + (w - E) := by
      have hsq : 0 ≤ (Real.sqrt (Vbar - E) - Real.sqrt (w - E)) ^ 2 := sq_nonneg _
      have h1 : Real.sqrt (Vbar - E) ^ 2 = Vbar - E := Real.sq_sqrt hVE_pos.le
      have h2' : Real.sqrt (w - E) ^ 2 = w - E := Real.sq_sqrt (by linarith)
      linarith [show (Real.sqrt (Vbar - E) - Real.sqrt (w - E)) ^ 2 =
        Real.sqrt (Vbar - E) ^ 2 - 2 * Real.sqrt (Vbar - E) * Real.sqrt (w - E) +
          Real.sqrt (w - E) ^ 2 by ring]
    have hmul : Real.sqrt (w - E) * (2 * Real.sqrt (Vbar - E)) ≤
        (Real.sqrt (Vbar - E) + (w - Vbar) / (2 * Real.sqrt (Vbar - E))) *
          (2 * Real.sqrt (Vbar - E)) := by
      have hdiv : (w - Vbar) / (2 * Real.sqrt (Vbar - E)) * (2 * Real.sqrt (Vbar - E)) = w - Vbar :=
        div_mul_cancel₀ _ (by positivity)
      calc
        Real.sqrt (w - E) * (2 * Real.sqrt (Vbar - E))
            = 2 * Real.sqrt (Vbar - E) * Real.sqrt (w - E) := by ring
        _ ≤ (Vbar - E) + (w - E) := h2
        _ = 2 * (Vbar - E) + (w - Vbar) := by ring
        _ = 2 * (Real.sqrt (Vbar - E) ^ 2) + (w - Vbar) := by rw [Real.sq_sqrt hVE_pos.le]
        _ = Real.sqrt (Vbar - E) * (2 * Real.sqrt (Vbar - E)) + (w - Vbar) := by ring
        _ = (Real.sqrt (Vbar - E) + (w - Vbar) / (2 * Real.sqrt (Vbar - E))) *
              (2 * Real.sqrt (Vbar - E)) := by rw [add_mul, hdiv]
    exact le_of_mul_le_mul_right hmul (by positivity)
  unfold wkbEnvelope
  split_ifs with h2E
  · have h_at_zero : (0 : ℝ) ≤ Real.sqrt (Vbar - E) + (0 - Vbar) / (2 * Real.sqrt (Vbar - E)) := by
      have hmul : (0 : ℝ) ≤ (Real.sqrt (Vbar - E) + (0 - Vbar) / (2 * Real.sqrt (Vbar - E))) *
          (2 * Real.sqrt (Vbar - E)) := by
        have hdiv : ((0 : ℝ) - Vbar) / (2 * Real.sqrt (Vbar - E)) * (2 * Real.sqrt (Vbar - E)) = -Vbar := by
          rw [div_mul_cancel₀ _ (by positivity)]; ring
        calc
          (0 : ℝ) ≤ Vbar - 2 * E := by linarith
          _ = 2 * (Vbar - E) - Vbar := by ring
          _ = 2 * (Real.sqrt (Vbar - E) ^ 2) - Vbar := by rw [Real.sq_sqrt hVE_pos.le]
          _ = Real.sqrt (Vbar - E) * (2 * Real.sqrt (Vbar - E)) + (-Vbar) := by ring
          _ = (Real.sqrt (Vbar - E) + (0 - Vbar) / (2 * Real.sqrt (Vbar - E))) *
                (2 * Real.sqrt (Vbar - E)) := by rw [add_mul, hdiv]
      exact nonneg_of_mul_nonneg_left hmul (by positivity)
    have h_at_2E : (2 * E) / (2 * Real.sqrt E) ≤
        Real.sqrt (Vbar - E) + (2 * E - Vbar) / (2 * Real.sqrt (Vbar - E)) := by
      have h2E_eq : (2 * E) / (2 * Real.sqrt E) = Real.sqrt (2 * E - E) := by
        have hs : Real.sqrt E ≠ 0 := by positivity
        calc
          (2 * E) / (2 * Real.sqrt E) = E / Real.sqrt E := by ring
          _ = (Real.sqrt E * Real.sqrt E) / Real.sqrt E := by rw [Real.mul_self_sqrt hE.le]
          _ = Real.sqrt E := mul_div_cancel_right₀ _ hs
          _ = Real.sqrt (2 * E - E) := by ring_nf
      rw [h2E_eq]
      exact hconc (2 * E) (by linarith)
    let θ := u / (2 * E)
    have hθ0 : 0 ≤ θ := by positivity
    have hθ1 : θ ≤ 1 := (div_le_one (by positivity)).mpr h2E
    have hlin_L : u / (2 * Real.sqrt E) = (1 - θ) * 0 + θ * ((2 * E) / (2 * Real.sqrt E)) := by
      dsimp [θ]
      field_simp [hE.ne']
      ring
    have hlin_R : Real.sqrt (Vbar - E) + (u - Vbar) / (2 * Real.sqrt (Vbar - E)) =
        (1 - θ) * (Real.sqrt (Vbar - E) + (0 - Vbar) / (2 * Real.sqrt (Vbar - E))) +
        θ * (Real.sqrt (Vbar - E) + (2 * E - Vbar) / (2 * Real.sqrt (Vbar - E))) := by
      dsimp [θ]
      field_simp [hE.ne', hsq_pos.ne']
      ring
    rw [hlin_L, hlin_R]
    exact add_le_add (mul_le_mul_of_nonneg_left h_at_zero (by linarith))
      (mul_le_mul_of_nonneg_left h_at_2E hθ0)
  · push Not at h2E
    exact hconc u (by linarith)

/-- **Theorem A (Core Forbidden Regime)** & **Theorem B (Turning-Point Concave-Envelope Theorem)**:
    For any non-negative barrier `V : Fin m → ℝ` (`V i ≥ 0`) with fixed integrated sum
    `∑ i, V i = m * Vbar` and `Vbar ≥ 2 * E` (with `E > 0`, `dx ≥ 0`), the uniform
    rectangular barrier `fun _ : Fin m => Vbar` maximizes `gamowDisc V E dx`. -/
theorem uniform_maximizes_gamowDisc {m : ℕ} (V : Fin m → ℝ) (E dx Vbar : ℝ)
    (hE : 0 < E) (hdx : 0 ≤ dx) (hVbar : 2 * E ≤ Vbar)
    (hV_nonneg : ∀ i, 0 ≤ V i)
    (harea : ∑ i : Fin m, V i = (m : ℝ) * Vbar) :
    gamowDisc V E dx ≤ gamowDisc (fun _ : Fin m => Vbar) E dx := by
  unfold gamowDisc
  have hcoef : 0 ≤ Real.sqrt 2 * dx := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hcoef
  have hpoint : ∀ i : Fin m, Real.sqrt (max (V i - E) 0) ≤
      Real.sqrt (Vbar - E) + (V i - Vbar) / (2 * Real.sqrt (Vbar - E)) := fun i =>
    (sqrt_sub_le_wkbEnvelope hE (hV_nonneg i)).trans (wkbEnvelope_le_tangent hE hVbar (hV_nonneg i))
  have hsum_div : ∀ d : ℝ,
      ∑ i : Fin m, (V i - Vbar) / d = (∑ i : Fin m, (V i - Vbar)) / d := by
    intro d; simp only [div_eq_mul_inv, ← Finset.sum_mul]
  calc
    ∑ i : Fin m, Real.sqrt (max (V i - E) 0)
        ≤ ∑ i : Fin m, (Real.sqrt (Vbar - E) + (V i - Vbar) / (2 * Real.sqrt (Vbar - E))) :=
          Finset.sum_le_sum fun i _ => hpoint i
    _ = (∑ _ : Fin m, Real.sqrt (Vbar - E)) +
          (∑ i : Fin m, (V i - Vbar)) / (2 * Real.sqrt (Vbar - E)) := by
          rw [Finset.sum_add_distrib, hsum_div]
    _ = (m : ℝ) * Real.sqrt (Vbar - E) +
          ((∑ i : Fin m, V i) - (m : ℝ) * Vbar) / (2 * Real.sqrt (Vbar - E)) := by
          simp [Finset.sum_sub_distrib]
    _ = (m : ℝ) * Real.sqrt (Vbar - E) := by
          rw [harea, sub_self, zero_div, add_zero]
    _ = ∑ _ : Fin m, Real.sqrt (max (Vbar - E) 0) := by
          have hmax : max (Vbar - E) 0 = Vbar - E := max_eq_left (by linarith)
          simp [hmax]

/-- Strict separation: if `Vbar > 2 * E` and `V` is not everywhere equal to `Vbar`,
    then `gamowDisc V E dx < gamowDisc (fun _ : Fin m => Vbar) E dx` (for `dx > 0`). -/
theorem uniform_strictly_maximizes_gamowDisc {m : ℕ} (V : Fin m → ℝ) (E dx Vbar : ℝ)
    (hE : 0 < E) (hdx : 0 < dx) (hVbar : 2 * E < Vbar)
    (hV_nonneg : ∀ i, 0 ≤ V i)
    (harea : ∑ i : Fin m, V i = (m : ℝ) * Vbar)
    (hnonconst : ∃ i : Fin m, V i ≠ Vbar) :
    gamowDisc V E dx < gamowDisc (fun _ : Fin m => Vbar) E dx := by
  unfold gamowDisc
  have hcoef : 0 < Real.sqrt 2 * dx := by positivity
  refine mul_lt_mul_of_pos_left ?_ hcoef
  have hVE_pos : 0 < Vbar - E := by linarith
  have hsq_pos : 0 < Real.sqrt (Vbar - E) := Real.sqrt_pos.mpr hVE_pos
  have hpoint : ∀ i : Fin m, Real.sqrt (max (V i - E) 0) ≤
      Real.sqrt (Vbar - E) + (V i - Vbar) / (2 * Real.sqrt (Vbar - E)) := fun i =>
    (sqrt_sub_le_wkbEnvelope hE (hV_nonneg i)).trans (wkbEnvelope_le_tangent hE hVbar.le (hV_nonneg i))
  rcases hnonconst with ⟨i0, hi0⟩
  have hi0_strict : Real.sqrt (max (V i0 - E) 0) <
      Real.sqrt (Vbar - E) + (V i0 - Vbar) / (2 * Real.sqrt (Vbar - E)) := by
    by_cases h1 : V i0 ≤ E
    · have hmax : max (V i0 - E) 0 = 0 := max_eq_right (by linarith)
      rw [hmax, Real.sqrt_zero]
      have hmul : (0 : ℝ) < (Real.sqrt (Vbar - E) + (V i0 - Vbar) / (2 * Real.sqrt (Vbar - E))) *
          (2 * Real.sqrt (Vbar - E)) := by
        have hdiv : (V i0 - Vbar) / (2 * Real.sqrt (Vbar - E)) * (2 * Real.sqrt (Vbar - E)) =
            V i0 - Vbar := div_mul_cancel₀ _ (by positivity)
        calc
          (0 : ℝ) ≤ V i0 := hV_nonneg i0
          _ < Vbar - 2 * E + V i0 := by linarith
          _ = 2 * (Vbar - E) + (V i0 - Vbar) := by ring
          _ = 2 * (Real.sqrt (Vbar - E) ^ 2) + (V i0 - Vbar) := by rw [Real.sq_sqrt hVE_pos.le]
          _ = Real.sqrt (Vbar - E) * (2 * Real.sqrt (Vbar - E)) + (V i0 - Vbar) := by ring
          _ = (Real.sqrt (Vbar - E) + (V i0 - Vbar) / (2 * Real.sqrt (Vbar - E))) *
                (2 * Real.sqrt (Vbar - E)) := by rw [add_mul, hdiv]
      exact pos_of_mul_pos_left hmul (by positivity)
    · push Not at h1
      have hmax : max (V i0 - E) 0 = V i0 - E := max_eq_left (by linarith)
      rw [hmax]
      have hne_sqrt : Real.sqrt (Vbar - E) ≠ Real.sqrt (V i0 - E) := by
        intro heq
        have hsq := congrArg (fun x => x ^ 2) heq
        rw [Real.sq_sqrt hVE_pos.le, Real.sq_sqrt (by linarith)] at hsq
        exact hi0 (by linarith)
      have hsq_pos_diff : 0 < (Real.sqrt (Vbar - E) - Real.sqrt (V i0 - E)) ^ 2 :=
        sq_pos_of_ne_zero (sub_ne_zero.mpr hne_sqrt)
      have hmul : Real.sqrt (V i0 - E) * (2 * Real.sqrt (Vbar - E)) <
          (Real.sqrt (Vbar - E) + (V i0 - Vbar) / (2 * Real.sqrt (Vbar - E))) *
            (2 * Real.sqrt (Vbar - E)) := by
        have hdiv : (V i0 - Vbar) / (2 * Real.sqrt (Vbar - E)) * (2 * Real.sqrt (Vbar - E)) =
            V i0 - Vbar := div_mul_cancel₀ _ (by positivity)
        have h1' : Real.sqrt (Vbar - E) ^ 2 = Vbar - E := Real.sq_sqrt hVE_pos.le
        have h2' : Real.sqrt (V i0 - E) ^ 2 = V i0 - E := Real.sq_sqrt (by linarith)
        have hineq : 2 * Real.sqrt (Vbar - E) * Real.sqrt (V i0 - E) < (Vbar - E) + (V i0 - E) := by
          linarith [show (Real.sqrt (Vbar - E) - Real.sqrt (V i0 - E)) ^ 2 =
            Real.sqrt (Vbar - E) ^ 2 - 2 * Real.sqrt (Vbar - E) * Real.sqrt (V i0 - E) +
              Real.sqrt (V i0 - E) ^ 2 by ring]
        calc
          Real.sqrt (V i0 - E) * (2 * Real.sqrt (Vbar - E))
              = 2 * Real.sqrt (Vbar - E) * Real.sqrt (V i0 - E) := by ring
          _ < (Vbar - E) + (V i0 - E) := hineq
          _ = 2 * (Real.sqrt (Vbar - E) ^ 2) + (V i0 - Vbar) := by rw [h1']; ring
          _ = Real.sqrt (Vbar - E) * (2 * Real.sqrt (Vbar - E)) + (V i0 - Vbar) := by ring
          _ = (Real.sqrt (Vbar - E) + (V i0 - Vbar) / (2 * Real.sqrt (Vbar - E))) *
                (2 * Real.sqrt (Vbar - E)) := by rw [add_mul, hdiv]
      exact lt_of_mul_lt_mul_right hmul (by positivity)
  have hsum_div : ∀ d : ℝ,
      ∑ i : Fin m, (V i - Vbar) / d = (∑ i : Fin m, (V i - Vbar)) / d := by
    intro d; simp only [div_eq_mul_inv, ← Finset.sum_mul]
  calc
    ∑ i : Fin m, Real.sqrt (max (V i - E) 0)
        < ∑ i : Fin m, (Real.sqrt (Vbar - E) + (V i - Vbar) / (2 * Real.sqrt (Vbar - E))) :=
          Finset.sum_lt_sum (fun i _ => hpoint i) ⟨i0, Finset.mem_univ i0, hi0_strict⟩
    _ = (m : ℝ) * Real.sqrt (Vbar - E) := by
          rw [Finset.sum_add_distrib, hsum_div]
          simp [Finset.sum_sub_distrib, harea]
    _ = ∑ _ : Fin m, Real.sqrt (max (Vbar - E) 0) := by
          have hmax : max (Vbar - E) 0 = Vbar - E := max_eq_left (by linarith)
          simp [hmax]

end QuantumCert
