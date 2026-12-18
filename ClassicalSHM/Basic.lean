/-
Copyright (c) 2026 Benjamin Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Frohman
-/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Simple harmonic motion: period and frequency

For the simple harmonic motion `x(t) = A * cos (ω * t + φ)` with angular frequency `ω > 0`,
this file defines the position, the period `T = 2 * π / ω` and the frequency `ν = ω / (2 * π)`,
and proves:

* `T > 0` and `ν > 0`;
* `ν = 1 / T`, `T = 1 / ν` and `T * ν = 1`;
* `ω = 2 * π * ν` and `ω = 2 * π / T`;
* `x(t + T) = x(t)`, i.e. `x` is periodic with period `T`, and `x(t + k * T) = x(t)` for every `k : ℤ`;
* if `A ≠ 0`, every positive period `P` of `x` is a positive integer multiple of `T`,
  hence `T ≤ P`: `T` is the minimal positive period.
-/

namespace ClassicalSHM

/-- The position `x(t) = A * cos (ω * t + φ)` of a simple harmonic motion. -/
noncomputable def shmPosition (A ω φ t : ℝ) : ℝ := A * Real.cos (ω * t + φ)

/-- The period `T = 2 * π / ω` of a simple harmonic motion with angular frequency `ω`. -/
noncomputable def shmPeriod (ω : ℝ) : ℝ := 2 * Real.pi / ω

/-- The frequency `ν = ω / (2 * π)` of a simple harmonic motion with angular frequency `ω`. -/
noncomputable def shmFrequency (ω : ℝ) : ℝ := ω / (2 * Real.pi)

theorem shmPeriod_pos {ω : ℝ} (hω : 0 < ω) : 0 < shmPeriod ω := by
  unfold shmPeriod
  positivity

theorem shmFrequency_pos {ω : ℝ} (hω : 0 < ω) : 0 < shmFrequency ω := by
  unfold shmFrequency
  positivity

/-- `ν = 1 / T`. -/
theorem shmFrequency_eq_one_div_period {ω : ℝ} (hω : 0 < ω) :
    shmFrequency ω = 1 / shmPeriod ω := by
  unfold shmFrequency shmPeriod
  have hω' : ω ≠ 0 := hω.ne'
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- `ν = T⁻¹`. -/
theorem shmFrequency_eq_inv_period {ω : ℝ} (hω : 0 < ω) :
    shmFrequency ω = (shmPeriod ω)⁻¹ := by
  rw [shmFrequency_eq_one_div_period hω, one_div]

/-- `T = 1 / ν`. -/
theorem shmPeriod_eq_one_div_frequency {ω : ℝ} (hω : 0 < ω) :
    shmPeriod ω = 1 / shmFrequency ω := by
  unfold shmFrequency shmPeriod
  have hω' : ω ≠ 0 := hω.ne'
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- `T * ν = 1`. -/
theorem shmPeriod_mul_frequency {ω : ℝ} (hω : 0 < ω) :
    shmPeriod ω * shmFrequency ω = 1 := by
  unfold shmFrequency shmPeriod
  have hω' : ω ≠ 0 := hω.ne'
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- `ω = 2 * π * ν`. -/
theorem angularFrequency_eq_two_pi_mul_frequency (ω : ℝ) :
    ω = 2 * Real.pi * shmFrequency ω := by
  unfold shmFrequency
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- `ω = 2 * π / T`. -/
theorem angularFrequency_eq_two_pi_div_period {ω : ℝ} (hω : 0 < ω) :
    ω = 2 * Real.pi / shmPeriod ω := by
  unfold shmPeriod
  have hω' : ω ≠ 0 := hω.ne'
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- The angular displacement over one period is `2 * π`. -/
theorem mul_shmPeriod {ω : ℝ} (hω : 0 < ω) : ω * shmPeriod ω = 2 * Real.pi := by
  unfold shmPeriod
  have hω' : ω ≠ 0 := hω.ne'
  field_simp

/-- `x(t + T) = x(t)`. -/
theorem shmPosition_add_period (A ω φ t : ℝ) (hω : 0 < ω) :
    shmPosition A ω φ (t + shmPeriod ω) = shmPosition A ω φ t := by
  unfold shmPosition
  rw [mul_add, mul_shmPeriod hω, add_right_comm, Real.cos_add_two_pi]

/-- The simple harmonic motion is periodic with period `T = 2 * π / ω`. -/
theorem shmPosition_periodic (A ω φ : ℝ) (hω : 0 < ω) :
    Function.Periodic (shmPosition A ω φ) (shmPeriod ω) :=
  fun t => shmPosition_add_period A ω φ t hω

/-- `x(t + k * T) = x(t)` for every integer `k`. -/
theorem shmPosition_add_int_mul_period (A ω φ t : ℝ) (hω : 0 < ω) (k : ℤ) :
    shmPosition A ω φ (t + k * shmPeriod ω) = shmPosition A ω φ t :=
  (shmPosition_periodic A ω φ hω).int_mul k t

/-- If `A ≠ 0` and `ω > 0`, every positive period `P` of `x(t) = A * cos (ω * t + φ)` is a
positive integer multiple of `T = 2 * π / ω`. -/
theorem shmPosition_period_eq_nat_mul (A ω φ : ℝ) (hA : A ≠ 0) (hω : 0 < ω) {P : ℝ}
    (hP : 0 < P) (hper : ∀ t, shmPosition A ω φ (t + P) = shmPosition A ω φ t) :
    ∃ k : ℕ, 0 < k ∧ P = k * shmPeriod ω := by
  -- Evaluate the periodicity at `t = -φ / ω`, where the phase vanishes.
  have h0 := hper (-φ / ω)
  unfold shmPosition at h0
  have e1 : ω * (-φ / ω + P) + φ = ω * P := by
    field_simp
    ring
  have e2 : ω * (-φ / ω) + φ = 0 := by
    field_simp
    ring
  rw [e1, e2, Real.cos_zero, mul_one] at h0
  have hcos : Real.cos (ω * P) = 1 := mul_left_cancel₀ hA (by rw [mul_one]; exact h0)
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff (ω * P)).mp hcos
  -- `n * (2 * π) = ω * P > 0`, so `n > 0`.
  have hωP : 0 < ω * P := mul_pos hω hP
  have hn_pos : 0 < n := by
    by_contra hneg
    push Not at hneg
    have hn' : (n : ℝ) ≤ 0 := by exact_mod_cast hneg
    have : (n : ℝ) * (2 * Real.pi) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hn' (by positivity)
    linarith
  refine ⟨n.toNat, by omega, ?_⟩
  have hnk : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hn_pos.le
  unfold shmPeriod
  rw [hnk]
  field_simp
  linarith

/-- If `A ≠ 0` and `ω > 0`, the period `T = 2 * π / ω` is the minimal positive period of
`x(t) = A * cos (ω * t + φ)`. -/
theorem shmPosition_minimal_period (A ω φ : ℝ) (hA : A ≠ 0) (hω : 0 < ω) {P : ℝ}
    (hP : 0 < P) (hper : ∀ t, shmPosition A ω φ (t + P) = shmPosition A ω φ t) :
    shmPeriod ω ≤ P := by
  obtain ⟨k, hk, rfl⟩ := shmPosition_period_eq_nat_mul A ω φ hA hω hP hper
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hT := shmPeriod_pos hω
  nlinarith

end ClassicalSHM
