/-
Copyright (c) 2026 Benjamin Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Frohman
-/

import ClassicalSHM

/-! Axiom audit of every public theorem of `ClassicalSHM`. -/

#print axioms ClassicalSHM.shmPeriod_pos
#print axioms ClassicalSHM.shmFrequency_pos
#print axioms ClassicalSHM.shmFrequency_eq_one_div_period
#print axioms ClassicalSHM.shmFrequency_eq_inv_period
#print axioms ClassicalSHM.shmPeriod_eq_one_div_frequency
#print axioms ClassicalSHM.shmPeriod_mul_frequency
#print axioms ClassicalSHM.angularFrequency_eq_two_pi_mul_frequency
#print axioms ClassicalSHM.angularFrequency_eq_two_pi_div_period
#print axioms ClassicalSHM.mul_shmPeriod
#print axioms ClassicalSHM.shmPosition_add_period
#print axioms ClassicalSHM.shmPosition_periodic
#print axioms ClassicalSHM.shmPosition_add_int_mul_period
#print axioms ClassicalSHM.shmPosition_period_eq_nat_mul
#print axioms ClassicalSHM.shmPosition_minimal_period
