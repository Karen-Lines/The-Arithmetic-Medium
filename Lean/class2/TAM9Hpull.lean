/-
  TAM 9 -- discharging `hpull` in TAM 8's mod-27 certificate.

  Core Lean 4 only (no Mathlib), same as Mod27Certificate.lean, which this file imports unchanged.
  Build:   lean -o Mod27Certificate.olean Mod27Certificate.lean
           LEAN_PATH=.:$LEAN_PATH lean TAM9Hpull.lean        (see the run script)

  Contents
   §1  Levels, residue counts mod 27, dead-end counts, the true state `Xtree t`.
   §2  Lemma (a), the tree is a play of the game from t ≥ 3:
         `tree_step`        every level-(t+1) vertex is 2y (y at level t) or (2x-1)/3
                            (x ≡ 2 mod 3 at level t-1), counted with multiplicity;
         `odd_child_legal`  that odd grandchild is a dead end iff x ≡ 5 mod 9, and otherwise
                            its residue mod 27 is one of the three lifts the game allows;
         `resCount_step`, `deadEnds_step`  the same, stated for the residue and dead-end counts;
         `tree_step_fails_at_2`  the rule is false at t = 2 (4 at level 2 has no odd child).
   §3  Lemma (b), the pullback inequality  Φ(v)·X_t ≤ v·X_{t+1}  for every functional v, t ≥ 3.
   §4  `hpull` discharged, and the unconditional theorem  ∀ d ≥ 9, N_d ≤ 6 b_d.
-/
import Mod27Certificate

namespace TAM8

/-! ## §1  Levels and counts -/

/-- `N d`: number of vertices at depth `d`. -/
def N (d : Nat) : Nat := (level d).length
/-- `b d`: number of class-2 vertices (≡ 2 mod 3) at depth `d`. -/
def b (d : Nat) : Nat := ((level d).filter (fun x => x % 3 == 2)).length
/-- Residue count mod 27 at depth `d`. -/
def resCount (d r : Nat) : Int := countRes (level d) r
/-- Dead ends at depth `d`: vertices ≡ 0 mod 3 (they have no odd descendants). -/
def deadEnds (d : Nat) : Int := countMult3 (level d)
/-- The true state of the tree at level `t` (the `X t` of `q_ge_one_sixth`). -/
def Xtree (t : Nat) : List Int := stateOf (level (t - 1)) (level t)

theorem Xtree_9 : Xtree 9 = X9 := rfl

/-- Weighted sum over a list of vertices. -/
def sumW (w : Nat → Int) : List Nat → Int
  | [] => 0
  | x :: xs => w x + sumW w xs

theorem sumW_append (w : Nat → Int) : ∀ (l m : List Nat), sumW w (l ++ m) = sumW w l + sumW w m
  | [], m => by simp [sumW]
  | x :: l, m => by simp only [List.cons_append, sumW, sumW_append w l m]; omega

theorem sumW_add (f g : Nat → Int) : ∀ l, sumW (fun x => f x + g x) l = sumW f l + sumW g l
  | [] => rfl
  | x :: l => by simp only [sumW, sumW_add f g l]; omega

theorem sumW_congr (f g : Nat → Int) (h : ∀ x, f x = g x) : ∀ l, sumW f l = sumW g l
  | [] => rfl
  | x :: l => by simp only [sumW, h x, sumW_congr f g h l]

theorem sumW_congr_mem (f g : Nat → Int) :
    ∀ l : List Nat, (∀ x ∈ l, f x = g x) → sumW f l = sumW g l
  | [], _ => rfl
  | x :: l, h => by
      simp only [sumW]
      rw [h x (by simp), sumW_congr_mem f g l (fun y hy => h y (by simp [hy]))]

theorem sumW_le (f g : Nat → Int) (h : ∀ x, f x ≤ g x) : ∀ l, sumW f l ≤ sumW g l
  | [] => Int.le_refl 0
  | x :: l => by
      have h1 := h x
      have h2 := sumW_le f g h l
      simp only [sumW]; omega

/-! ## §2  Lemma (a): the tree is a play of the game (t ≥ 3) -/

/-- Contribution of `y` to the next level through its odd child, as in `nextLevel`. -/
def oddW (w : Nat → Int) (y : Nat) : Int :=
  if (y % 6 == 4 && decide (y > 4)) = true then w ((y - 1) / 3) else 0

/-- Odd grandchild of a level-(t-1) vertex `x`, as the game sees it. -/
def oddChildW (w : Nat → Int) (x : Nat) : Int :=
  if x % 3 = 2 then w ((2 * x - 1) / 3) else 0

theorem sumW_nextLevel (w : Nat → Int) : ∀ C : List Nat,
    sumW w (nextLevel C) = sumW (fun y => w (2 * y) + oddW w y) C
  | [] => rfl
  | y :: C => by
      have ih := sumW_nextLevel w C
      unfold nextLevel at ih ⊢
      simp only [List.flatMap_cons, sumW_append, ih]
      by_cases c : (y % 6 == 4 && decide (y > 4)) = true
      · rw [ite_eq_left c]; simp only [sumW, oddW]; rw [ite_eq_left c]; all_goals omega
      · rw [ite_eq_right c]; simp only [sumW, oddW]; rw [ite_eq_right c]; all_goals omega

theorem one_not_mem_next (L : List Nat) : 1 ∉ nextLevel L := by
  intro h
  unfold nextLevel at h
  rw [List.mem_flatMap] at h
  obtain ⟨v, _, hv⟩ := h
  by_cases c : (v % 6 == 4 && decide (v > 4)) = true
  · rw [ite_eq_left c] at hv
    simp at c hv; omega
  · rw [ite_eq_right c] at hv
    simp at hv; omega

theorem two_not_mem_next (L : List Nat) (h1 : 1 ∉ L) : 2 ∉ nextLevel L := by
  intro h
  unfold nextLevel at h
  rw [List.mem_flatMap] at h
  obtain ⟨v, hvL, hv⟩ := h
  have hv1 : v ≠ 1 := fun e => h1 (e ▸ hvL)
  by_cases c : (v % 6 == 4 && decide (v > 4)) = true
  · rw [ite_eq_left c] at hv
    simp at c hv; omega
  · rw [ite_eq_right c] at hv
    simp at hv; omega

/-- 2 lies only at level 1; in particular not at level t-1 for t ≥ 3. -/
theorem two_not_mem_level (s : Nat) : 2 ∉ level (s + 2) :=
  two_not_mem_next _ (one_not_mem_next _)

theorem step_elem (w : Nat → Int) (x : Nat) (hx : x ≠ 2) :
    oddW w (2 * x) + oddW (oddW w) x = oddChildW w x := by
  unfold oddChildW oddW
  by_cases h : x % 3 = 2
  · have c1 : (2 * x % 6 == 4 && decide (2 * x > 4)) = true := by simp; omega
    have c2 : ¬ (x % 6 == 4 && decide (x > 4)) = true := by simp; omega
    rw [ite_eq_left c1, ite_eq_right c2, ite_eq_left h]; omega
  · rw [ite_eq_right h]
    have c1 : ¬ (2 * x % 6 == 4 && decide (2 * x > 4)) = true := by simp; omega
    rw [ite_eq_right c1]
    by_cases c2 : (x % 6 == 4 && decide (x > 4)) = true
    · have c3 : ¬ ((x - 1) / 3 % 6 == 4 && decide ((x - 1) / 3 > 4)) = true := by
        simp at c2 ⊢; omega
      rw [ite_eq_left c2, ite_eq_right c3]; omega
    · rw [ite_eq_right c2]; omega

/-- **Lemma (a), counting form.** For t ≥ 3, for every weight `w`,
    Σ_{z ∈ L_{t+1}} w z = Σ_{y ∈ L_t} w (2y) + Σ_{x ∈ L_{t-1}, x ≡ 2 (3)} w ((2x-1)/3). -/
theorem tree_step (w : Nat → Int) (t : Nat) (ht : 3 ≤ t) :
    sumW w (level (t + 1)) =
      sumW (fun y => w (2 * y)) (level t) + sumW (oddChildW w) (level (t - 1)) := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 3 := ⟨t - 3, by omega⟩
  rw [show s + 3 - 1 = s + 2 by omega]
  have e1 : level (s + 3 + 1) = nextLevel (level (s + 3)) := rfl
  have e2 : level (s + 3) = nextLevel (level (s + 2)) := rfl
  have h2 : sumW (oddW w) (level (s + 3)) = sumW (oddChildW w) (level (s + 2)) := by
    rw [e2, sumW_nextLevel]
    exact sumW_congr_mem _ _ _ (fun x hx => step_elem w x (fun e => two_not_mem_level s (e ▸ hx)))
  rw [e1, sumW_nextLevel, sumW_add (fun y => w (2 * y)) (oddW w), h2]

/-- The rule is false at t = 2: level 1 = {2} would predict the odd child 1 at level 3. -/
theorem tree_step_fails_at_2 : ¬ ∀ w : Nat → Int,
    sumW w (level 3) = sumW (fun y => w (2 * y)) (level 2) + sumW (oddChildW w) (level 1) := by
  intro h
  have := h (fun z => if z = 1 then 1 else 0)
  revert this; decide

theorem lifts_table : ∀ m, m < 81 → m % 3 = 2 → m % 9 ≠ 5 →
    ((2 * m - 1) / 3 % 27 = c (m % 27) ∨ (2 * m - 1) / 3 % 27 = c (m % 27) + 9 ∨
     (2 * m - 1) / 3 % 27 = c (m % 27) + 18) := by decide

/-- **Lemma (a), legality of the move.** The odd grandchild u = (2x-1)/3 of a class-2 vertex x
    is a dead end exactly when x ≡ 5 mod 9 (the game's `dead`), and otherwise u is a unit whose
    residue mod 27 is one of the three lifts the adversary may choose. -/
theorem odd_child_legal (x : Nat) (h : x % 3 = 2) :
    (x % 9 = 5 → (2 * x - 1) / 3 % 3 = 0) ∧
    (x % 9 ≠ 5 → (2 * x - 1) / 3 % 3 ≠ 0 ∧ (2 * x - 1) / 3 % 27 ∈ lifts (x % 27)) := by
  refine ⟨fun _ => by omega, fun hd => ⟨by omega, ?_⟩⟩
  have key := lifts_table (x % 81) (Nat.mod_lt _ (by decide)) (by omega) (by omega)
  have e1 : (2 * (x % 81) - 1) / 3 % 27 = (2 * x - 1) / 3 % 27 := by omega
  have e2 : x % 81 % 27 = x % 27 := by omega
  rw [e1, e2] at key
  unfold lifts
  simp only [List.mem_cons, List.mem_nil_iff, or_false]
  exact key

theorem countRes_cons (x : Nat) (L : List Nat) (r : Nat) :
    countRes (x :: L) r = (if x % 27 = r then 1 else 0) + countRes L r := by
  by_cases h : x % 27 = r <;> simp [countRes, h] <;> omega

theorem countMult3_cons (x : Nat) (L : List Nat) :
    countMult3 (x :: L) = (if x % 3 = 0 then 1 else 0) + countMult3 L := by
  by_cases h : x % 3 = 0 <;> simp [countMult3, h] <;> omega

theorem countRes_eq_sumW (L : List Nat) (r : Nat) :
    countRes L r = sumW (fun z => if z % 27 = r then 1 else 0) L := by
  induction L with
  | nil => rfl
  | cons x L ih => rw [countRes_cons, ih]; rfl

theorem countMult3_eq_sumW (L : List Nat) :
    countMult3 L = sumW (fun z => if z % 3 = 0 then 1 else 0) L := by
  induction L with
  | nil => rfl
  | cons x L ih => rw [countMult3_cons, ih]; rfl

/-- Residue counts mod 27 at level t+1 from levels t and t-1 (t ≥ 3). -/
theorem resCount_step (t r : Nat) (ht : 3 ≤ t) :
    resCount (t + 1) r =
      sumW (fun y => if 2 * y % 27 = r then 1 else 0) (level t) +
      sumW (oddChildW (fun z => if z % 27 = r then 1 else 0)) (level (t - 1)) := by
  unfold resCount; rw [countRes_eq_sumW]; exact tree_step _ t ht

/-- Dead-end count at level t+1 from levels t and t-1 (t ≥ 3). -/
theorem deadEnds_step (t : Nat) (ht : 3 ≤ t) :
    deadEnds (t + 1) =
      sumW (fun y => if 2 * y % 3 = 0 then 1 else 0) (level t) +
      sumW (oddChildW (fun z => if z % 3 = 0 then 1 else 0)) (level (t - 1)) := by
  unfold deadEnds; rw [countMult3_eq_sumW]; exact tree_step _ t ht

/-! ## §3  Lemma (b): the pullback inequality -/

/-! ### Linear algebra on `dot` -/

theorem dot_zeros : ∀ (v : List Int) (n : Nat), dot v (List.replicate n 0) = 0
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | a :: as, n + 1 => by
      show a * 0 + dot as (List.replicate n 0) = 0
      rw [dot_zeros as n]; omega

theorem dot_basis : ∀ (v : List Int) (k n : Nat),
    dot v (List.replicate k 0 ++ 1 :: List.replicate n 0) = get v k
  | [], k, n => by
      show 0 = ([] : List Int).getD k 0
      simp
  | a :: as, 0, n => by
      show a * 1 + dot as (List.replicate n 0) = a
      rw [dot_zeros]; omega
  | a :: as, k + 1, n => by
      show a * 0 + dot as (List.replicate k 0 ++ 1 :: List.replicate n 0) = as.getD k 0
      rw [dot_basis as k n]; unfold get; omega

theorem dot_add : ∀ (v a b : List Int), a.length = b.length →
    dot v (List.zipWith (· + ·) a b) = dot v a + dot v b
  | [], _, _, _ => rfl
  | _ :: _, [], [], _ => rfl
  | _ :: _, [], _ :: _, h => by simp at h
  | _ :: _, _ :: _, [], h => by simp at h
  | x :: v, a :: as, b :: bs, h => by
      show x * (a + b) + dot v (List.zipWith (· + ·) as bs) = (x * a + dot v as) + (x * b + dot v bs)
      rw [dot_add v as bs (by simpa using h), Int.mul_add]; omega

/-! ### Coordinates -/

theorem units_eq : units = [1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 19, 20, 22, 23, 25, 26] := by
  decide

theorem unit_table : ∀ m, m < 27 → m % 3 ≠ 0 → idx m < 18 ∧ units.getD (idx m) 0 = m := by
  decide

theorem idx_mod (x : Nat) : idx x = idx (x % 27) := by
  unfold idx; rw [Nat.mod_mod]

theorem alpha_congr (v : List Int) {a c : Nat} (h : a % 27 = c % 27) : alpha v a = alpha v c := by
  unfold alpha idx; rw [h]

theorem beta_congr (v : List Int) {a c : Nat} (h : a % 27 = c % 27) : beta v a = beta v c := by
  unfold beta idx; rw [h]

theorem blocks_getD (f g : Nat → Int) (h : Int) (i : Nat) (hi : i < 18) :
    (units.map f ++ units.map g ++ [h]).getD i 0 = f (units.getD i 0) ∧
    (units.map f ++ units.map g ++ [h]).getD (18 + i) 0 = g (units.getD i 0) := by
  rw [units_eq]
  match i, hi with
  | 0, _ => exact ⟨rfl, rfl⟩
  | 1, _ => exact ⟨rfl, rfl⟩
  | 2, _ => exact ⟨rfl, rfl⟩
  | 3, _ => exact ⟨rfl, rfl⟩
  | 4, _ => exact ⟨rfl, rfl⟩
  | 5, _ => exact ⟨rfl, rfl⟩
  | 6, _ => exact ⟨rfl, rfl⟩
  | 7, _ => exact ⟨rfl, rfl⟩
  | 8, _ => exact ⟨rfl, rfl⟩
  | 9, _ => exact ⟨rfl, rfl⟩
  | 10, _ => exact ⟨rfl, rfl⟩
  | 11, _ => exact ⟨rfl, rfl⟩
  | 12, _ => exact ⟨rfl, rfl⟩
  | 13, _ => exact ⟨rfl, rfl⟩
  | 14, _ => exact ⟨rfl, rfl⟩
  | 15, _ => exact ⟨rfl, rfl⟩
  | 16, _ => exact ⟨rfl, rfl⟩
  | 17, _ => exact ⟨rfl, rfl⟩
  | n + 18, h => omega

theorem blocks_getD36 (f g : Nat → Int) (h : Int) :
    (units.map f ++ units.map g ++ [h]).getD 36 0 = h := by
  rw [units_eq]; rfl

theorem Phi_A (v : List Int) (x : Nat) (hx : x % 3 ≠ 0) :
    alpha (Phi v) x = (if x % 27 % 3 == 1 then 0 else if dead (x % 27) then gamma v
      else minList ((lifts (x % 27)).map (beta v))) := by
  obtain ⟨hlt, hget⟩ := unit_table (x % 27) (Nat.mod_lt _ (by decide)) (by omega)
  show (Phi v).getD (idx x) 0 = _
  rw [idx_mod x]
  unfold Phi
  rw [(blocks_getD _ _ _ _ hlt).1, hget]

theorem Phi_B (v : List Int) (x : Nat) (hx : x % 3 ≠ 0) :
    beta (Phi v) x = alpha v (x % 27) + beta v (2 * (x % 27) % 27) := by
  obtain ⟨hlt, hget⟩ := unit_table (x % 27) (Nat.mod_lt _ (by decide)) (by omega)
  show (Phi v).getD (18 + idx x) 0 = _
  rw [idx_mod x]
  unfold Phi
  rw [(blocks_getD _ _ _ _ hlt).2, hget]

theorem Phi_M (v : List Int) : gamma (Phi v) = gamma v := by
  show (Phi v).getD 36 0 = _
  unfold Phi
  exact blocks_getD36 _ _ _

/-! ### A state is a sum of one basis vector per vertex -/

/-- Weight of a level-(t-1) vertex under the functional `v` (the α block). -/
def wA (v : List Int) (x : Nat) : Int := if x % 3 = 0 then 0 else alpha v x
/-- Weight of a level-t vertex under `v` (the β block, or γ for a dead end). -/
def wB (v : List Int) (y : Nat) : Int := if y % 3 = 0 then gamma v else beta v y

def ea (x : Nat) : List Int :=
  units.map (fun r => if x % 27 = r then 1 else 0) ++ units.map (fun _ => 0) ++ [0]
def eb (y : Nat) : List Int :=
  units.map (fun _ => 0) ++ units.map (fun r => if y % 27 = r then 1 else 0) ++
    [if y % 3 = 0 then 1 else 0]

theorem ea_table : ∀ m, m < 27 →
    (units.map (fun r => if m = r then (1 : Int) else 0) ++ units.map (fun _ => (0 : Int)) ++ [0]) =
    (if m % 3 = 0 then List.replicate 37 0
     else List.replicate (idx m) 0 ++ 1 :: List.replicate (36 - idx m) 0) := by
  decide

theorem eb_table : ∀ m, m < 27 →
    (units.map (fun _ => (0 : Int)) ++ units.map (fun r => if m = r then (1 : Int) else 0) ++
      [if m % 3 = 0 then (1 : Int) else 0]) =
    (if m % 3 = 0 then List.replicate 36 0 ++ 1 :: List.replicate 0 0
     else List.replicate (18 + idx m) 0 ++ 1 :: List.replicate (18 - idx m) 0) := by
  decide

theorem dot_ea (v : List Int) (x : Nat) : dot v (ea x) = wA v x := by
  have h := ea_table (x % 27) (Nat.mod_lt _ (by decide))
  unfold ea wA alpha
  rw [h, idx_mod x]
  by_cases hc : x % 3 = 0
  · rw [ite_eq_left (show x % 27 % 3 = 0 by omega), ite_eq_left hc]; exact dot_zeros v 37
  · rw [ite_eq_right (show ¬ x % 27 % 3 = 0 by omega), ite_eq_right hc]; exact dot_basis v _ _

theorem dot_eb (v : List Int) (y : Nat) : dot v (eb y) = wB v y := by
  have h := eb_table (y % 27) (Nat.mod_lt _ (by decide))
  have e : y % 3 = y % 27 % 3 := by omega
  unfold eb wB
  rw [e, h]
  unfold gamma beta
  rw [idx_mod y]
  by_cases hc : y % 27 % 3 = 0
  · rw [ite_eq_left hc, ite_eq_left hc]; exact dot_basis v 36 0
  · rw [ite_eq_right hc, ite_eq_right hc]; exact dot_basis v _ _

theorem len_ea (x : Nat) : (ea x).length = 37 := by simp [ea, units_eq]
theorem len_eb (y : Nat) : (eb y).length = 37 := by simp [eb, units_eq]
theorem len_stateOf (P C : List Nat) : (stateOf P C).length = 37 := by simp [stateOf, units_eq]

theorem stateOf_consA (x : Nat) (P C : List Nat) :
    stateOf (x :: P) C = List.zipWith (· + ·) (ea x) (stateOf P C) := by
  simp [stateOf, ea, units_eq, countRes_cons]

theorem stateOf_consB (y : Nat) (P C : List Nat) :
    stateOf P (y :: C) = List.zipWith (· + ·) (eb y) (stateOf P C) := by
  simp [stateOf, eb, units_eq, countRes_cons, countMult3_cons]

theorem stateOf_nil : stateOf [] [] = List.replicate 37 0 := by decide

theorem dot_state_nil (v : List Int) : ∀ C, dot v (stateOf [] C) = sumW (wB v) C
  | [] => by rw [stateOf_nil, dot_zeros]; rfl
  | y :: C => by
      rw [stateOf_consB, dot_add _ _ _ (by rw [len_eb, len_stateOf]), dot_eb, dot_state_nil v C]
      rfl

/-- `v · X = Σ_{x ∈ P} wA v x + Σ_{y ∈ C} wB v y` for the state built from levels `P`, `C`. -/
theorem dot_state (v : List Int) : ∀ P C, dot v (stateOf P C) = sumW (wA v) P + sumW (wB v) C
  | [], C => by rw [dot_state_nil]; show _ = 0 + _; omega
  | x :: P, C => by
      rw [stateOf_consA, dot_add _ _ _ (by rw [len_ea, len_stateOf]), dot_ea, dot_state v P C]
      simp only [sumW]; omega

/-! ### The two per-vertex facts -/

theorem foldl_min_le_init : ∀ (l : List Int) (a : Int), l.foldl min a ≤ a
  | [], a => Int.le_refl a
  | x :: l, a => Int.le_trans (foldl_min_le_init l (min a x)) (Int.min_le_left a x)

theorem foldl_min_le_mem : ∀ (l : List Int) (a c : Int), c ∈ l → l.foldl min a ≤ c
  | [], _, _, h => by simp at h
  | x :: l, a, c, h => by
      rcases List.mem_cons.1 h with rfl | h
      · exact Int.le_trans (foldl_min_le_init l (min a c)) (Int.min_le_right a c)
      · exact foldl_min_le_mem l (min a x) c h

theorem minList_le : ∀ (l : List Int) (c : Int), c ∈ l → minList l ≤ c
  | [], _, h => by simp at h
  | a :: as, c, h => by
      rcases List.mem_cons.1 h with rfl | h
      · exact foldl_min_le_init as c
      · exact foldl_min_le_mem as a c h

/-- Level-t vertices: Φ's β block is exactly "own α weight + β weight of the child 2y". -/
theorem E1 (v : List Int) (y : Nat) : wB (Phi v) y = wA v y + wB v (2 * y) := by
  unfold wB wA
  by_cases h : y % 3 = 0
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left (show 2 * y % 3 = 0 by omega), Phi_M]; omega
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right (show ¬ 2 * y % 3 = 0 by omega), Phi_B v y h,
      alpha_congr v (Nat.mod_mod y 27),
      beta_congr v (show 2 * (y % 27) % 27 % 27 = 2 * y % 27 by omega)]

/-- Level-(t-1) vertices: Φ's α block is at most the weight of the actual odd grandchild. -/
theorem E2 (v : List Int) (x : Nat) : wA (Phi v) x ≤ oddChildW (wB v) x := by
  unfold wA oddChildW
  by_cases h0 : x % 3 = 0
  · rw [ite_eq_left h0, ite_eq_right (show ¬ x % 3 = 2 by omega)]; exact Int.le_refl 0
  · rw [ite_eq_right h0, Phi_A v x h0]
    by_cases h1 : x % 3 = 1
    · have e : (x % 27 % 3 == 1) = true := by simp only [beq_iff_eq]; omega
      rw [ite_eq_left e, ite_eq_right (show ¬ x % 3 = 2 by omega)]; exact Int.le_refl 0
    · have h2 : x % 3 = 2 := by omega
      have e : ¬ (x % 27 % 3 == 1) = true := by simp only [beq_iff_eq]; omega
      rw [ite_eq_right e, ite_eq_left h2]
      unfold wB dead
      by_cases hd : x % 9 = 5
      · have e2 : (x % 27 % 9 == 5) = true := by simp only [beq_iff_eq]; omega
        rw [ite_eq_left e2, ite_eq_left ((odd_child_legal x h2).1 hd)]; exact Int.le_refl _
      · have e2 : ¬ (x % 27 % 9 == 5) = true := by simp only [beq_iff_eq]; omega
        obtain ⟨hu, hmem⟩ := (odd_child_legal x h2).2 hd
        rw [ite_eq_right e2, ite_eq_right hu, beta_congr v (Nat.mod_mod ((2 * x - 1) / 3) 27).symm]
        exact minList_le _ _ (List.mem_map.2 ⟨_, hmem, rfl⟩)

/-- **Lemma (b), pullback inequality.** For every functional `v` and every t ≥ 3,
    Φ(v) · X_t ≤ v · X_{t+1} on the true states of the tree. -/
theorem pullback (v : List Int) (t : Nat) (ht : 3 ≤ t) :
    dot (Phi v) (Xtree t) ≤ dot v (Xtree (t + 1)) := by
  unfold Xtree
  rw [show t + 1 - 1 = t by omega, dot_state, dot_state, tree_step (wB v) t ht,
    sumW_congr _ _ (E1 v) (level t), sumW_add]
  have := sumW_le _ _ (E2 v) (level (t - 1))
  omega

/-! ## §4  `hpull` discharged; the unconditional bound -/

theorem Xtree_nonneg (t : Nat) : (Xtree t).all (fun z => decide (0 ≤ z)) = true := by
  simp [Xtree, stateOf, countRes, countMult3]

/-- The hypothesis `hpull` of `q_ge_one_sixth`, now proved. -/
theorem hpull_tree : ∀ t, 9 ≤ t → ∀ j, dot (vs (j + 1)) (Xtree t) ≤ dot (vs j) (Xtree (t + 1)) :=
  fun t ht j => pullback (vs j) t (by omega)

theorem v0_table : ∀ m, m < 27 → m % 3 ≠ 0 →
    get v0 (idx m) = 0 ∧ get v0 (18 + idx m) = (if m % 3 = 2 then 5 else -1) := by
  decide

theorem wA_v0 (x : Nat) : wA v0 x = 0 := by
  unfold wA
  by_cases h : x % 3 = 0
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    have := (v0_table (x % 27) (Nat.mod_lt _ (by decide)) (by omega)).1
    unfold alpha; rw [idx_mod x]; exact this

theorem wB_v0 (y : Nat) : wB v0 y = if y % 3 = 2 then 5 else -1 := by
  unfold wB
  by_cases h : y % 3 = 0
  · rw [ite_eq_left h, ite_eq_right (show ¬ y % 3 = 2 by omega)]; decide
  · rw [ite_eq_right h]
    have := (v0_table (y % 27) (Nat.mod_lt _ (by decide)) (by omega)).2
    rw [show y % 27 % 3 = y % 3 by omega] at this
    unfold beta; rw [idx_mod y]; exact this

theorem sumW_wA_v0 : ∀ P : List Nat, sumW (wA v0) P = 0
  | [] => rfl
  | x :: P => by simp only [sumW, wA_v0, sumW_wA_v0 P]; rfl

theorem sumW_wB_v0 : ∀ C : List Nat,
    sumW (wB v0) C = 6 * ((C.filter (fun x => x % 3 == 2)).length : Int) - (C.length : Int)
  | [] => rfl
  | y :: C => by
      simp only [sumW, wB_v0, sumW_wB_v0 C]
      by_cases h : y % 3 = 2 <;> simp [h] <;> omega

/-- **Main theorem, unconditional.** For every depth d ≥ 9, N_d ≤ 6 b_d, i.e. q_d ≥ 1/6. -/
theorem six_b_ge_N : ∀ d, 9 ≤ d → N d ≤ 6 * b d := by
  intro d hd
  have key := q_ge_one_sixth Xtree Xtree_9 (fun t _ => Xtree_nonneg t) hpull_tree d hd
  unfold Xtree at key
  rw [dot_state, sumW_wA_v0, sumW_wB_v0] at key
  unfold N b
  omega

end TAM8

#print axioms TAM8.tree_step
#print axioms TAM8.odd_child_legal
#print axioms TAM8.pullback
#print axioms TAM8.six_b_ge_N
