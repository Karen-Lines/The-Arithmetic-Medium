/-
  TAM 8 -- Lean 4 check of the modulus-27 certificate for  q_d ≥ 1/6  (d ≥ 9).
  Companion to "Pointwise bounds on the branching density of the inverse Collatz tree", §4.3.

  Core Lean 4 only (no Mathlib).  Run:   lean Mod27Certificate.lean

  WHAT THIS FILE MACHINE-CHECKS (by kernel reduction, `decide`; no `native_decide`):
   (A) The data.  The levels L_8, L_9 are computed from the tree rule, the state X_9 from them,
       and v_0 = 6b - N and its iterates v_{j+1} = Φ(v_j) from the definition of Φ (lifts and
       dead classes are computed from r mod 27, not typed in).
   (B) (C1)  v_8 - v_2 ≥ 0 in all 37 coordinates            (the certificate, μ_2 = 1)
       (C2)  v_j · X_9 ≥ 0 for j = 0..7                       (start state lies in the cone)
       and that these agree with Table 2 of the note.
   (C) Theorem 3.6 of the note (cone invariance), in abstract form, and its instance for this
       certificate: IF the tree's states form a play along which every Φ-pullback inequality
       holds (Lemma 3.5 + Lemma 3.3 of the note), THEN v_0 · X_t ≥ 0, i.e. 6 b_t ≥ N_t, for all t ≥ 9.

  WHAT IT DOES NOT CHECK (still proofs by hand in the note):
   * Lemma 3.3: the tree is a play of the game for every t ≥ 3.
   * Lemma 3.5: the pullback inequality v·X' ≥ Φ(v)·X for every admissible move.
  These enter `q_ge_one_sixth` below as the explicit hypothesis `hpull`.
-/

namespace TAM8

/-! ## The tree -/

def nextLevel (L : List Nat) : List Nat :=
  L.flatMap (fun v => if v % 6 == 4 && v > 4 then [2 * v, (v - 1) / 3] else [2 * v])

def level : Nat → List Nat
  | 0 => [1]
  | d + 1 => nextLevel (level d)

example : level 8 = [256, 42, 40, 6] := by decide
example : level 9 = [512, 85, 84, 80, 13, 12] := by decide

/-! ## The game modulo 27 -/

/-- Units mod 27, in increasing order (18 of them). -/
def units : List Nat := (List.range 27).filter (fun r => r % 3 != 0)

example : units.length = 18 := by decide

/-- Position of a unit in `units`. -/
def idx (r : Nat) : Nat := units.findIdx (· == r % 27)

def get (v : List Int) (i : Nat) : Int := v.getD i 0

/-- A functional is a list of 37 integers: α (18, on x_{t-1}), β (18, on x_t), γ (on m_t). -/
def alpha (v : List Int) (r : Nat) : Int := get v (idx r)
def beta  (v : List Int) (r : Nat) : Int := get v (18 + idx r)
def gamma (v : List Int) : Int := get v 36

/-- Residue of the odd grandchild (2w-1)/3 modulo 9, for a unit w ≡ r ≡ 2 (mod 3). -/
def c (r : Nat) : Nat := ((2 * r - 1) / 3) % 9
/-- Its three lifts modulo 27. -/
def lifts (r : Nat) : List Nat := [c r, c r + 9, c r + 18]
def dead (r : Nat) : Bool := r % 9 == 5

def minList : List Int → Int
  | [] => 0
  | a :: as => as.foldl min a

/-- The worst-case pullback Φ of the note (Definition before Lemma 3.5). -/
def Phi (v : List Int) : List Int :=
  units.map (fun r =>
      if r % 3 == 1 then 0
      else if dead r then gamma v
      else minList ((lifts r).map (beta v)))
  ++ units.map (fun r => alpha v r + beta v ((2 * r) % 27))
  ++ [gamma v]

/-- v_0 = 6 b - N  (claim q ≥ 1/6). -/
def v0 : List Int :=
  units.map (fun _ => 0) ++ units.map (fun r => if r % 3 == 2 then 5 else -1) ++ [-1]

def vs : Nat → List Int
  | 0 => v0
  | j + 1 => Phi (vs j)

/-! ## The true state X_t -/

def countRes (L : List Nat) (r : Nat) : Int := (L.filter (fun x => x % 27 == r)).length
def countMult3 (L : List Nat) : Int := (L.filter (fun x => x % 3 == 0)).length

def stateOf (prev cur : List Nat) : List Int :=
  units.map (countRes prev) ++ units.map (countRes cur) ++ [countMult3 cur]

def X9 : List Int := stateOf (level 8) (level 9)

def dot : List Int → List Int → Int
  | a :: as, b :: bs => a * b + dot as bs
  | _, _ => 0

/-! ## (B) The certificate checks -/

/-- (C1): v_8 - v_2 ≥ 0 coordinatewise (37 coordinates). -/
theorem C1 : ((vs 8).zip (vs 2)).all (fun p => decide (0 ≤ p.1 - p.2)) = true := by decide

theorem len_vs8 : (vs 8).length = 37 := by decide
theorem len_vs2 : (vs 2).length = 37 := by decide
theorem len_X9 : X9.length = 37 := by decide

/-- (C2): the start state X_9 is in the cone. -/
theorem C2 : (List.range 8).all (fun j => decide (0 ≤ dot (vs j) X9)) = true := by decide

/-- The dot products printed in the note: 6, 6, 16, 14, 22, 12, 12, 13. -/
theorem C2_values : (List.range 8).map (fun j => dot (vs j) X9) = [6, 6, 16, 14, 22, 12, 12, 13] := by
  decide

/-- Direct check at d = 9: 6 b_9 - N_9 = 6 ≥ 0. -/
theorem level9 : dot v0 X9 = 6 := by decide

/-- Agreement with Table 2 of the note (two sample columns; the full table is printed by #eval). -/
theorem table_v8 : vs 8 =
  [0, 6, 0, -1, 0, 1, 0, 8, 0, -1, 0, 4, 0, 6, 0, -1, 0, -1,
   5, 8, 6, 11, 1, 16, 4, 15, -1, 11, 7, 14, 5, 7, 5, 5, 1, 14, -1] := by decide
theorem table_X9 : X9 =
  [0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2] := by decide

/-! ## (C) Cone invariance -/

/-- Pointwise sum lemma: dot a X = dot (a - b) X + dot b X. -/
theorem dot_split : ∀ (a b X : List Int), a.length = b.length →
    dot a X = dot (List.zipWith (· - ·) a b) X + dot b X
  | [], [], _, _ => by simp [dot]
  | _ :: _, [], _, h => by simp at h
  | [], _ :: _, _, h => by simp at h
  | _ :: _, _ :: _, [], _ => by simp [dot]
  | a :: as, b :: bs, x :: xs, h => by
      have h' : as.length = bs.length := by simpa using h
      have ih := dot_split as bs xs h'
      simp only [dot, List.zipWith_cons_cons]
      rw [ih]; simp only [Int.sub_mul]; omega

theorem dot_nonneg : ∀ (a X : List Int), a.all (fun t => decide (0 ≤ t)) = true →
    X.all (fun t => decide (0 ≤ t)) = true → 0 ≤ dot a X
  | [], _, _, _ => by simp [dot]
  | _ :: _, [], _, _ => by simp [dot]
  | a :: as, x :: xs, ha, hx => by
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at ha hx
      have := dot_nonneg as xs ha.2 hx.2
      simp only [dot]
      have : 0 ≤ a * x := Int.mul_nonneg ha.1 hx.1
      omega

theorem C1' : (List.zipWith (· - ·) (vs 8) (vs 2)).all (fun t => decide (0 ≤ t)) = true := by
  decide

/-- The closing step of Theorem 3.6 for μ_2 = 1: on nonnegative X, v_2·X ≥ 0 ⇒ v_8·X ≥ 0. -/
theorem close (X : List Int) (hX : X.all (fun t => decide (0 ≤ t)) = true)
    (h2 : 0 ≤ dot (vs 2) X) : 0 ≤ dot (vs 8) X := by
  rw [dot_split (vs 8) (vs 2) X (by rw [len_vs8, len_vs2])]
  have := dot_nonneg _ X C1' hX
  omega

/-- Theorem 3.6 (abstract form). `f j` are the functionals, `n` the last one in the cone,
    `pull` the pullback inequality along the trajectory, `close'` the closing certificate. -/
theorem cone_invariance (traj : Nat → List Int) (f : Nat → List Int) (n t0 : Nat)
    (nonneg : ∀ t, t0 ≤ t → (traj t).all (fun z => decide (0 ≤ z)) = true)
    (pull : ∀ t, t0 ≤ t → ∀ j, dot (f (j + 1)) (traj t) ≤ dot (f j) (traj (t + 1)))
    (close' : ∀ X : List Int, X.all (fun z => decide (0 ≤ z)) = true →
        (∀ j, j ≤ n → 0 ≤ dot (f j) X) → 0 ≤ dot (f (n + 1)) X)
    (start : ∀ j, j ≤ n → 0 ≤ dot (f j) (traj t0)) :
    ∀ t, t0 ≤ t → ∀ j, j ≤ n → 0 ≤ dot (f j) (traj t) := by
  intro t ht
  obtain ⟨k, rfl⟩ : ∃ k, t = t0 + k := ⟨t - t0, by omega⟩
  clear ht
  induction k with
  | zero => simpa using start
  | succ k ih =>
      intro j hj
      have hp := pull (t0 + k) (by omega) j
      rw [show t0 + (k + 1) = t0 + k + 1 by omega]
      by_cases hjn : j < n
      · have := ih (j + 1) hjn; omega
      · have hj' : j = n := by omega
        subst hj'
        have := close' (traj (t0 + k)) (nonneg (t0 + k) (by omega)) ih
        omega

/-- **Main statement for the mod-27 certificate.**
    Let `X t` be the true states of the tree (`X 9 = X9`).  Assume the pullback inequality
    v_{j+1}·X_t ≤ v_j·X_{t+1} for t ≥ 9 (this is Lemma 3.5 applied to the move of Lemma 3.3,
    proved by hand in the note).  Then v_0·X_t ≥ 0, i.e. 6 b_t ≥ N_t, for every t ≥ 9. -/
theorem q_ge_one_sixth (X : Nat → List Int) (h9 : X 9 = X9)
    (nonneg : ∀ t, 9 ≤ t → (X t).all (fun z => decide (0 ≤ z)) = true)
    (hpull : ∀ t, 9 ≤ t → ∀ j, dot (vs (j + 1)) (X t) ≤ dot (vs j) (X (t + 1))) :
    ∀ t, 9 ≤ t → 0 ≤ dot v0 (X t) := by
  intro t ht
  have key := cone_invariance X vs 7 9 nonneg hpull
    (fun Y hY hall => close Y hY (hall 2 (by omega)))
    (by
      intro j hj
      rw [h9]
      have hC2 := C2
      have hj8 : j < 8 := by omega
      rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j
      all_goals first | omega | decide)
    t ht 0 (by omega)
  simpa [vs] using key

end TAM8

open TAM8 in
#eval (List.range 9).map vs
open TAM8 in
#eval X9
#print axioms TAM8.q_ge_one_sixth
