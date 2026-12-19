-- The Arithmetic Medium: the L1 statements of the paper, over the natural numbers.
-- Core Lean 4 only (no Mathlib).

namespace ArithmeticMedium

/-- One step of the Collatz map. -/
def collatz (n : Nat) : Nat := if n % 2 = 0 then n / 2 else 3 * n + 1

/-- The map applied k times. -/
def iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => iter k (collatz n)

/-! ## The trigger -/

/-- Every odd n > 1 has the trigger parent 3n + 1, which passes the Parity Gate and the Eddy Guard. -/
theorem trigger_parent (n : Nat) (hodd : n % 2 = 1) (h1 : n > 1) :
    (3 * n + 1) % 6 = 4 ∧ 3 * n + 1 > 4 ∧ (3 * n + 1 - 1) / 3 = n := by
  omega

/-- A trigger child is odd, and 3c + 1 recovers its parent. -/
theorem trigger_child (m : Nat) (h : m % 6 = 4) :
    (m - 1) / 3 % 2 = 1 ∧ 3 * ((m - 1) / 3) + 1 = m := by
  omega

/-! ## The address: doubling adds one to the depth -/

theorem collatz_double (m : Nat) : collatz (2 * m) = m := by
  unfold collatz
  have h : 2 * m % 2 = 0 := by omega
  rw [ite_eq_left h]
  omega

/-- Halving away a power of two: a halvings take 2^a * m to m. -/
theorem halve_power (a m : Nat) : iter a (2 ^ a * m) = m := by
  induction a generalizing m with
  | zero => simp [iter]
  | succ a ih =>
    show iter a (collatz (2 ^ (a + 1) * m)) = m
    have h : 2 ^ (a + 1) * m = 2 * (2 ^ a * m) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ a) 2, Nat.mul_assoc]
    rw [h, collatz_double, ih]

/-! ## The Hexagonal Lemma -/

theorem odd_square_mod_eight (n : Nat) (h : n % 2 = 1) : n * n % 8 = 1 := by
  have h8 : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
  rw [Nat.mul_mod]
  rcases h8 with h8 | h8 | h8 | h8 <;> rw [h8]

/-- For odd n, three steps take n^2 to (3n^2 + 1)/4: one odd step, then exactly two halvings. -/
theorem hexagonal_steps (n : Nat) (h : n % 2 = 1) :
    iter 3 (n * n) = (3 * (n * n) + 1) / 4 ∧ (3 * (n * n) + 1) / 4 % 2 = 1 := by
  have hs := odd_square_mod_eight n h
  generalize n * n = x at hs ⊢
  have h1 : collatz x = 3 * x + 1 := by
    unfold collatz; rw [ite_eq_right (by omega)]
  have h2 : collatz (3 * x + 1) = (3 * x + 1) / 2 := by
    unfold collatz; rw [ite_eq_left (by omega)]
  have h3 : collatz ((3 * x + 1) / 2) = (3 * x + 1) / 4 := by
    unfold collatz; rw [ite_eq_left (by omega)]; omega
  refine ⟨?_, by omega⟩
  show collatz (collatz (collatz x)) = _
  rw [h1, h2, h3]

/-- (3n^2 + 1)/4 is the centered hexagonal number 3k^2 + 3k + 1, where n = 2k + 1. -/
theorem hexagonal_value (k : Nat) :
    3 * ((2 * k + 1) * (2 * k + 1)) + 1 = 4 * (3 * (k * k) + 3 * k + 1) := by
  have e : (2 * k + 1) * (2 * k + 1) = 4 * (k * k) + 4 * k + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one,
        Nat.mul_assoc 2 k (2 * k), Nat.mul_left_comm k 2 k, ← Nat.mul_assoc 2 2 (k * k)]
    omega
  rw [e]
  omega

/-! ## The Parity Fulcrum of an even perfect number -/

/-- If P = 0 mod 4, the odd step from P - 1 lands on a number with exactly one factor 2. -/
theorem fulcrum_below (P : Nat) (h : P % 4 = 0) (hP : P > 0) :
    (3 * (P - 1) + 1) % 4 = 2 := by
  omega

/-- If P = 0 mod 8, the odd step from P + 1 lands on a number with exactly two factors 2. -/
theorem fulcrum_above (P : Nat) (h : P % 8 = 0) :
    (3 * (P + 1) + 1) % 8 = 4 := by
  omega

/-- For p ≥ 4, the even perfect number 2^(p-1) (2^p - 1) is 0 mod 8. -/
theorem perfect_mod_eight (p M : Nat) (hp : p ≥ 4) : 2 ^ (p - 1) * M % 8 = 0 := by
  have e : 2 ^ (p - 1) = 8 * 2 ^ (p - 4) := by
    have : p - 1 = 3 + (p - 4) := by omega
    rw [this, Nat.pow_add]
  rw [e, Nat.mul_assoc]
  exact Nat.mul_mod_right 8 _

/-- The case P = 28 (p = 3), where P + 1 = 29 gives three halvings, not two. -/
theorem fulcrum_exception : 3 * 29 + 1 = 8 * 11 := by decide

end ArithmeticMedium
