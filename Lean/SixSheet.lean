-- The Six-Sheet Space: every theorem of the paper, over the natural numbers.
-- Core Lean 4 only (no Mathlib). Checked with Lean 4.37.1: no errors, warnings or sorry.

namespace ArithmeticMedium.SixSheet

/-! Doubling on sheets -/

theorem double_image (k : Nat) :
    2 * k % 6 = 0 \/ 2 * k % 6 = 2 \/ 2 * k % 6 = 4 := by omega

theorem double_fibre (k : Nat) : 2 * (k + 3) % 6 = 2 * k % 6 := by omega

/-! The trigger -/

theorem trigger_odd (n : Nat) (h : n % 6 = 4) :
    (n - 1) / 3 % 2 = 1 /\ 3 * ((n - 1) / 3) + 1 = n := by omega

theorem trigger_mod18_4  (n : Nat) (h : n % 18 = 4)  : (n - 1) / 3 % 6 = 1 := by omega
theorem trigger_mod18_10 (n : Nat) (h : n % 18 = 10) : (n - 1) / 3 % 6 = 3 := by omega
theorem trigger_mod18_16 (n : Nat) (h : n % 18 = 16) : (n - 1) / 3 % 6 = 5 := by omega

/-- Sheet 4 does not determine the sheet of the trigger. -/
theorem trigger_not_mod6 :
    (10 - 1) / 3 % 6 = 3 /\ (16 - 1) / 3 % 6 = 5 /\ (22 - 1) / 3 % 6 = 1 := by
  decide

/-! Branching rule -/

theorem mult3_dead_end (m k : Nat) (h : m % 3 = 0) : Not (2 ^ k * m % 6 = 4) := by
  have h3 : 2 ^ k * m % 3 = 0 := by
    rw [Nat.mul_mod, h, Nat.mul_zero, Nat.zero_mod]
  generalize 2 ^ k * m = x at h3 |-
  omega

theorem sheet1_gate (m : Nat) (h : m % 6 = 1) : 4 * m % 6 = 4 := by omega
theorem sheet5_gate (m : Nat) (h : m % 6 = 5) : 2 * m % 6 = 4 := by omega

/-- Sheet 4 recurs every second doubling and is left by every single one. -/
theorem gate_period (x : Nat) (h : x % 6 = 4) :
    4 * x % 6 = 4 /\ 2 * x % 6 = 2 := by omega

/-! The ladder and its sheet cycle -/

/-- If 3c + 1 = x, then 3(4c + 1) + 1 = 4x: two more doublings give the next child. -/
theorem ladder_step (x c : Nat) (h : 3 * c + 1 = x) :
    3 * (4 * c + 1) + 1 = 4 * x := by omega

theorem cycle_1 (c : Nat) (h : c % 6 = 1) : (4 * c + 1) % 6 = 5 := by omega
theorem cycle_5 (c : Nat) (h : c % 6 = 5) : (4 * c + 1) % 6 = 3 := by omega
theorem cycle_3 (c : Nat) (h : c % 6 = 3) : (4 * c + 1) % 6 = 1 := by omega

/-! First child by m mod 18 (m > 1) -/

theorem first_child_1  (m : Nat) (h : m % 18 = 1)  : (4 * m - 1) / 3 % 6 = 1 := by omega
theorem first_child_7  (m : Nat) (h : m % 18 = 7)  : (4 * m - 1) / 3 % 6 = 3 := by omega
theorem first_child_13 (m : Nat) (h : m % 18 = 13) : (4 * m - 1) / 3 % 6 = 5 := by omega
theorem first_child_5  (m : Nat) (h : m % 18 = 5)  : (2 * m - 1) / 3 % 6 = 3 := by omega
theorem first_child_11 (m : Nat) (h : m % 18 = 11) : (2 * m - 1) / 3 % 6 = 1 := by omega
theorem first_child_17 (m : Nat) (h : m % 18 = 17) : (2 * m - 1) / 3 % 6 = 5 := by omega

end ArithmeticMedium.SixSheet
