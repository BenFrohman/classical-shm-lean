/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace ClassicalSHM

variable {A ω φ : ℝ}

/-- The fundamental period of the simple harmonic motion solution
    x(t) = A * cos(ω * t + φ) for ω > 0. -/
def harmonicPeriod (ω : ℝ) (hω : 0 < ω) : ℝ := 2 * Real.pi / ω

/-- The frequency ν = 1/T = ω / (2 * π). -/
def harmonicFrequency (ω : ℝ) (hω : 0 < ω) : ℝ := ω / (2 * Real.pi)

theorem harmonicPeriod_pos (ω : ℝ) (hω : 0 < ω) : 0 < harmonicPeriod ω hω := by
  unfold harmonicPeriod
  positivity

theorem harmonic_cos_periodic (hω : 0 < ω) :
    ∀ t, Real.cos (ω * (t + harmonicPeriod ω hω) + φ) = Real.cos (ω * t + φ) := by
  intro t
  unfold harmonicPeriod
  have : ω * (2 * Real.pi / ω) = 2 * Real.pi := by field_simp [hω.ne']
  rw [this]
  exact Real.cos_add_two_pi _

theorem frequency_eq_one_over_period (hω : 0 < ω) :
    harmonicFrequency ω hω = 1 / harmonicPeriod ω hω := by
  unfold harmonicFrequency harmonicPeriod
  field_simp [hω.ne']
  ring

theorem omega_eq_two_pi_over_period (hω : 0 < ω) :
    ω = 2 * Real.pi / harmonicPeriod ω hω := by
  unfold harmonicPeriod
  field_simp [hω.ne']

end ClassicalSHM
