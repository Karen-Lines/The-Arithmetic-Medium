/-
  TAM 9, part 2 -- the TAM 5 certificate method for any modulus 3^k, and the mod-81 certificate.

  Core Lean 4 only (no Mathlib, no native_decide). Imports TAM9Hpull (which imports the unchanged
  Mod27Certificate) only to reuse the modulus-free facts: the tree, `tree_step` (Lemma (a)),
  `dot` and its linear algebra, and `cone_invariance` (Theorem 3.6).

  Contents
   §1  The game modulo 3^k, defined as in class2_bound.py (`setup`, `Phi`, `claim_functional`).
   §2  `Tables k`: the finite facts about residues mod 3^k that the proof needs. Each is a
       bounded statement, checked per modulus by `decide` / `omega`.
   §3  For every k with `Tables k`: the pullback inequality Φ(v)·X_t ≤ v·X_{t+1} on the true
       tree (t ≥ 3), and `bound_of_certificate`: a certificate (v_{n+1} - Σ μ_j v_j ≥ 0
       coefficientwise, start state in the cone) gives  num·N_t ≤ den·b_t  for all t ≥ t0.
   §4  Instances: mod 81 (q ≥ 1/4, d ≥ 9), and as cross-checks mod 9 (q ≥ 1/7) and mod 27 (q ≥ 1/6).
       Multipliers are those of class2_certificates.json, scaled to integers.
-/
import TAM9Hpull

set_option maxRecDepth 100000

namespace TAM9

open TAM8 (dot get minList level nextLevel countMult3 sumW oddChildW tree_step N b
  dot_add dot_zeros dot_basis sumW_add sumW_congr sumW_le minList_le countMult3_cons
  cone_invariance dot_split dot_nonneg)

/-! ## §1  The game modulo 3^k -/

def P (k : Nat) : Nat := 3 ^ k
def Q (k : Nat) : Nat := 3 ^ (k - 1)
/-- Units mod 3^k, in increasing order. -/
def units (k : Nat) : List Nat := (List.range (P k)).filter (fun r => r % 3 != 0)
def U (k : Nat) : Nat := (units k).length
def idx (k r : Nat) : Nat := (units k).findIdx (· == r % P k)

/-- A functional has 2U+1 coordinates: α (on level t-1), β (on level t), γ (on m_t). -/
def alpha (k : Nat) (v : List Int) (r : Nat) : Int := get v (idx k r)
def beta (k : Nat) (v : List Int) (r : Nat) : Int := get v (U k + idx k r)
def gamma (k : Nat) (v : List Int) : Int := get v (2 * U k)

/-- Residue mod 3^(k-1) of the odd grandchild (2w-1)/3, for w ≡ r (mod 3^k). -/
def c (k r : Nat) : Nat := ((2 * r - 1) / 3) % Q k
/-- Its three possible residues mod 3^k (the adversary's choice). -/
def lifts (k r : Nat) : List Nat := [c k r, c k r + Q k, c k r + 2 * Q k]
def dead (k r : Nat) : Bool := c k r % 3 == 0

/-- Worst-case pullback Φ (class2_bound.py `Phi`). -/
def Phi (k : Nat) (v : List Int) : List Int :=
  (units k).map (fun r =>
      if r % 3 == 1 then 0
      else if dead k r then gamma k v
      else minList ((lifts k r).map (beta k v)))
  ++ (units k).map (fun r => alpha k v r + beta k v ((2 * r) % P k))
  ++ [gamma k v]

/-- The claim  q ≥ num/den  as the functional  den·b - num·N  (class2_bound.py `claim_functional`). -/
def claim (k : Nat) (num den : Int) : List Int :=
  (units k).map (fun _ => 0) ++ (units k).map (fun r => if r % 3 = 2 then den - num else -num)
    ++ [-num]

def vs (k : Nat) (num den : Int) : Nat → List Int
  | 0 => claim k num den
  | j + 1 => Phi k (vs k num den j)

def countRes (k : Nat) (L : List Nat) (r : Nat) : Int := (L.filter (fun x => x % P k == r)).length

def stateOf (k : Nat) (prev cur : List Nat) : List Int :=
  (units k).map (countRes k prev) ++ (units k).map (countRes k cur) ++ [countMult3 cur]

/-- The true state of the tree at level t, mod 3^k. -/
def Xtree (k t : Nat) : List Int := stateOf k (level (t - 1)) (level t)

/-! ## §2  The finite facts about residues mod 3^k -/

def eaL (k m : Nat) : List Int :=
  (units k).map (fun r => if m = r then 1 else 0) ++ (units k).map (fun _ => 0) ++ [0]
def ebL (k m : Nat) : List Int :=
  (units k).map (fun _ => 0) ++ (units k).map (fun r => if m = r then 1 else 0) ++
    [if m % 3 = 0 then 1 else 0]

structure Tables (k : Nat) : Prop where
  Ppos : 0 < P k
  modP3 : ∀ x, x % P k % 3 = x % 3
  dbl : ∀ y, 2 * (y % P k) % P k = 2 * y % P k
  unit : ∀ m, m < P k → m % 3 ≠ 0 → idx k m < U k ∧ (units k).getD (idx k m) 0 = m
  ea : ∀ m, m < P k → eaL k m = (if m % 3 = 0 then List.replicate (2 * U k + 1) 0
          else List.replicate (idx k m) 0 ++ 1 :: List.replicate (2 * U k - idx k m) 0)
  eb : ∀ m, m < P k → ebL k m = (if m % 3 = 0 then List.replicate (2 * U k) 0 ++ 1 :: List.replicate 0 0
          else List.replicate (U k + idx k m) 0 ++ 1 :: List.replicate (U k - idx k m) 0)
  /-- Lemma (a), legality of the move: the odd grandchild is a dead end exactly when the game
      says so, and otherwise its residue mod 3^k is one of the three lifts. -/
  odd : ∀ x, x % 3 = 2 →
    (dead k (x % P k) = true → (2 * x - 1) / 3 % 3 = 0) ∧
    (dead k (x % P k) = false → (2 * x - 1) / 3 % 3 ≠ 0 ∧ (2 * x - 1) / 3 % P k ∈ lifts k (x % P k))

/-! ## §3  The pullback inequality and the certificate theorem, for every k -/

/-! ### Lists -/

theorem getD_app_left : ∀ (l m : List Int) (i : Nat), i < l.length → (l ++ m).getD i 0 = l.getD i 0
  | [], _, _, h => by simp at h
  | _ :: _, _, 0, _ => rfl
  | _ :: l, m, i + 1, h => getD_app_left l m i (by simp at h; omega)

theorem getD_app_right : ∀ (l m : List Int) (i : Nat), (l ++ m).getD (l.length + i) 0 = m.getD i 0
  | [], m, i => by simp
  | a :: l, m, i => by
      rw [show (a :: l).length + i = (l.length + i) + 1 by simp; omega]
      exact getD_app_right l m i

theorem getD_map : ∀ (l : List Nat) (f : Nat → Int) (i : Nat), i < l.length →
    (l.map f).getD i 0 = f (l.getD i 0)
  | [], _, _, h => by simp at h
  | _ :: _, _, 0, _ => rfl
  | _ :: l, f, i + 1, h => getD_map l f i (by simp at h; omega)

theorem blocks (k : Nat) (f g : Nat → Int) (h : Int) (i : Nat) (hi : i < U k) :
    ((units k).map f ++ (units k).map g ++ [h]).getD i 0 = f ((units k).getD i 0) ∧
    ((units k).map f ++ (units k).map g ++ [h]).getD (U k + i) 0 = g ((units k).getD i 0) := by
  have hl : ((units k).map f).length = U k := by simp [U]
  constructor
  · rw [getD_app_left _ _ _ (by simp [U] at hi ⊢; omega), getD_app_left _ _ _ (by rw [hl]; exact hi),
      getD_map _ _ _ hi]
  · rw [getD_app_left _ _ _ (by simp [U] at hi ⊢; omega), ← hl, getD_app_right, getD_map _ _ _ hi]

theorem blocks_last (k : Nat) (f g : Nat → Int) (h : Int) :
    ((units k).map f ++ (units k).map g ++ [h]).getD (2 * U k) 0 = h := by
  rw [show 2 * U k = ((units k).map f ++ (units k).map g).length + 0 by simp [U]; omega,
    getD_app_right]
  rfl

theorem zipWith_app (f : Int → Int → Int) : ∀ (a b a' b' : List Int), a.length = a'.length →
    List.zipWith f (a ++ b) (a' ++ b') = List.zipWith f a a' ++ List.zipWith f b b'
  | [], _, [], _, _ => rfl
  | [], _, _ :: _, _, h => by simp at h
  | _ :: _, _, [], _, h => by simp at h
  | x :: a, b, y :: a', b', h => by
      simp only [List.cons_append, List.zipWith_cons_cons]
      rw [zipWith_app f a b a' b' (by simpa using h)]

theorem zipWith_mm (h : Int → Int → Int) (f g : Nat → Int) : ∀ l : List Nat,
    List.zipWith h (l.map f) (l.map g) = l.map (fun r => h (f r) (g r))
  | [] => rfl
  | r :: l => by simp only [List.map_cons, List.zipWith_cons_cons]; rw [zipWith_mm h f g l]

/-! ### Coordinates -/

theorem idx_mod (k x : Nat) : idx k x = idx k (x % P k) := by
  unfold idx; rw [Nat.mod_mod]

theorem alpha_congr (k : Nat) (v : List Int) {a a' : Nat} (h : a % P k = a' % P k) :
    alpha k v a = alpha k v a' := by
  unfold alpha idx; rw [h]

theorem beta_congr (k : Nat) (v : List Int) {a a' : Nat} (h : a % P k = a' % P k) :
    beta k v a = beta k v a' := by
  unfold beta idx; rw [h]

section
variable {k : Nat} (T : Tables k)
include T

theorem Phi_A (v : List Int) (x : Nat) (hx : x % 3 ≠ 0) :
    alpha k (Phi k v) x = (if x % P k % 3 == 1 then 0 else if dead k (x % P k) then gamma k v
      else minList ((lifts k (x % P k)).map (beta k v))) := by
  obtain ⟨hlt, hget⟩ := T.unit (x % P k) (Nat.mod_lt _ T.Ppos) (by rw [T.modP3]; exact hx)
  show (Phi k v).getD (idx k x) 0 = _
  rw [idx_mod k x]
  unfold Phi
  rw [(blocks k _ _ _ _ hlt).1, hget]

theorem Phi_B (v : List Int) (x : Nat) (hx : x % 3 ≠ 0) :
    beta k (Phi k v) x = alpha k v (x % P k) + beta k v (2 * (x % P k) % P k) := by
  obtain ⟨hlt, hget⟩ := T.unit (x % P k) (Nat.mod_lt _ T.Ppos) (by rw [T.modP3]; exact hx)
  show (Phi k v).getD (U k + idx k x) 0 = _
  rw [idx_mod k x]
  unfold Phi
  rw [(blocks k _ _ _ _ hlt).2, hget]

omit T in
theorem Phi_M (v : List Int) : gamma k (Phi k v) = gamma k v := by
  show (Phi k v).getD (2 * U k) 0 = _
  unfold Phi
  exact blocks_last k _ _ _

/-! ### A state is a sum of one basis vector per vertex -/

def wA (k : Nat) (v : List Int) (x : Nat) : Int := if x % 3 = 0 then 0 else alpha k v x
def wB (k : Nat) (v : List Int) (y : Nat) : Int := if y % 3 = 0 then gamma k v else beta k v y
def ea (k x : Nat) : List Int := eaL k (x % P k)
def eb (k y : Nat) : List Int := ebL k (y % P k)

theorem dot_ea (v : List Int) (x : Nat) : dot v (ea k x) = wA k v x := by
  unfold ea wA alpha
  rw [T.ea _ (Nat.mod_lt _ T.Ppos), idx_mod k x, T.modP3]
  by_cases hc : x % 3 = 0
  · rw [ite_eq_left hc, ite_eq_left hc]; exact dot_zeros v _
  · rw [ite_eq_right hc, ite_eq_right hc]; exact dot_basis v _ _

theorem dot_eb (v : List Int) (y : Nat) : dot v (eb k y) = wB k v y := by
  unfold eb wB gamma beta
  rw [T.eb _ (Nat.mod_lt _ T.Ppos), idx_mod k y, T.modP3]
  by_cases hc : y % 3 = 0
  · rw [ite_eq_left hc, ite_eq_left hc]; exact dot_basis v _ _
  · rw [ite_eq_right hc, ite_eq_right hc]; exact dot_basis v _ _

omit T in
theorem countRes_cons (x : Nat) (L : List Nat) (r : Nat) :
    countRes k (x :: L) r = (if x % P k = r then 1 else 0) + countRes k L r := by
  by_cases h : x % P k = r <;> simp [countRes, h] <;> omega

omit T in
theorem len_ea (x : Nat) : (ea k x).length = 2 * U k + 1 := by simp [ea, eaL, U]; omega
omit T in
theorem len_eb (y : Nat) : (eb k y).length = 2 * U k + 1 := by simp [eb, ebL, U]; omega
omit T in
theorem len_stateOf (Pl C : List Nat) : (stateOf k Pl C).length = 2 * U k + 1 := by
  simp [stateOf, U]; omega

omit T in
theorem stateOf_consA (x : Nat) (Pl C : List Nat) :
    stateOf k (x :: Pl) C = List.zipWith (· + ·) (ea k x) (stateOf k Pl C) := by
  have hf : countRes k (x :: Pl) = fun r => (if x % P k = r then 1 else 0) + countRes k Pl r :=
    funext (countRes_cons x Pl)
  unfold stateOf ea eaL
  rw [zipWith_app _ _ _ _ _ (by simp), zipWith_app _ _ _ _ _ (by simp), zipWith_mm, zipWith_mm, hf]
  simp

theorem stateOf_consB (y : Nat) (Pl C : List Nat) :
    stateOf k Pl (y :: C) = List.zipWith (· + ·) (eb k y) (stateOf k Pl C) := by
  have hf : countRes k (y :: C) = fun r => (if y % P k = r then 1 else 0) + countRes k C r :=
    funext (countRes_cons y C)
  unfold stateOf eb ebL
  rw [zipWith_app _ _ _ _ _ (by simp), zipWith_app _ _ _ _ _ (by simp), zipWith_mm, zipWith_mm, hf,
    countMult3_cons, T.modP3]
  simp

omit T in
theorem dot_allzero : ∀ (v X : List Int), (∀ z ∈ X, z = 0) → dot v X = 0
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | a :: v, x :: X, h => by
      show a * x + dot v X = 0
      rw [h x (by simp), dot_allzero v X (fun z hz => h z (by simp [hz]))]; omega

theorem dot_state_nil (v : List Int) : ∀ C, dot v (stateOf k [] C) = sumW (wB k v) C
  | [] => by
      rw [dot_allzero]
      · rfl
      · intro z hz; simp [stateOf, countRes, countMult3] at hz; omega
  | y :: C => by
      rw [stateOf_consB T, dot_add _ _ _ (by rw [len_eb, len_stateOf]), dot_eb T,
        dot_state_nil v C]
      rfl

theorem dot_state (v : List Int) : ∀ Pl C,
    dot v (stateOf k Pl C) = sumW (wA k v) Pl + sumW (wB k v) C
  | [], C => by rw [dot_state_nil T]; show _ = 0 + _; omega
  | x :: Pl, C => by
      rw [stateOf_consA, dot_add _ _ _ (by rw [len_ea, len_stateOf]), dot_ea T, dot_state v Pl C]
      simp only [sumW]; omega

/-! ### The two per-vertex facts and the pullback inequality -/

theorem E1 (v : List Int) (y : Nat) : wB k (Phi k v) y = wA k v y + wB k v (2 * y) := by
  unfold wB wA
  by_cases h : y % 3 = 0
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left (show 2 * y % 3 = 0 by omega), Phi_M]; omega
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right (show ¬ 2 * y % 3 = 0 by omega), Phi_B T v y h,
      alpha_congr k v (Nat.mod_mod y (P k)),
      beta_congr k v (show 2 * (y % P k) % P k % P k = 2 * y % P k by rw [Nat.mod_mod, T.dbl])]

theorem E2 (v : List Int) (x : Nat) : wA k (Phi k v) x ≤ oddChildW (wB k v) x := by
  unfold wA oddChildW
  have hm := T.modP3 x
  by_cases h0 : x % 3 = 0
  · rw [ite_eq_left h0, ite_eq_right (show ¬ x % 3 = 2 by omega)]; exact Int.le_refl 0
  · rw [ite_eq_right h0, Phi_A T v x h0]
    by_cases h1 : x % 3 = 1
    · have e : (x % P k % 3 == 1) = true := by simp only [beq_iff_eq]; omega
      rw [ite_eq_left e, ite_eq_right (show ¬ x % 3 = 2 by omega)]; exact Int.le_refl 0
    · have h2 : x % 3 = 2 := by omega
      have e : ¬ (x % P k % 3 == 1) = true := by simp only [beq_iff_eq]; omega
      rw [ite_eq_right e, ite_eq_left h2]
      unfold wB
      obtain ⟨hdead, hlive⟩ := T.odd x h2
      cases hd : dead k (x % P k)
      · obtain ⟨hu, hmem⟩ := hlive hd
        rw [ite_eq_right (show ¬ (false = true) by simp), ite_eq_right hu,
          beta_congr k v (Nat.mod_mod ((2 * x - 1) / 3) (P k)).symm]
        exact minList_le _ _ (List.mem_map.2 ⟨_, hmem, rfl⟩)
      · rw [ite_eq_left (rfl : true = true), ite_eq_left (hdead hd)]; exact Int.le_refl _

/-- **Pullback inequality, any modulus.** Φ(v)·X_t ≤ v·X_{t+1} on the true tree, t ≥ 3. -/
theorem pullback (v : List Int) (t : Nat) (ht : 3 ≤ t) :
    dot (Phi k v) (Xtree k t) ≤ dot v (Xtree k (t + 1)) := by
  unfold Xtree
  rw [show t + 1 - 1 = t by omega, dot_state T, dot_state T, tree_step (wB k v) t ht,
    sumW_congr _ _ (E1 T v) (level t), sumW_add]
  have := sumW_le _ _ (E2 T v) (level (t - 1))
  omega

/-! ### The claim functional -/

theorem wA_claim (num den : Int) (x : Nat) : wA k (claim k num den) x = 0 := by
  unfold wA
  by_cases h : x % 3 = 0
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    obtain ⟨hlt, _⟩ := T.unit (x % P k) (Nat.mod_lt _ T.Ppos) (by rw [T.modP3]; exact h)
    show (claim k num den).getD (idx k x) 0 = 0
    rw [idx_mod k x]; unfold claim
    rw [(blocks k _ _ _ _ hlt).1]

theorem wB_claim (num den : Int) (y : Nat) :
    wB k (claim k num den) y = if y % 3 = 2 then den - num else -num := by
  unfold wB
  by_cases h : y % 3 = 0
  · rw [ite_eq_left h, ite_eq_right (show ¬ y % 3 = 2 by omega)]
    show (claim k num den).getD (2 * U k) 0 = _
    unfold claim; exact blocks_last k _ _ _
  · rw [ite_eq_right h]
    obtain ⟨hlt, hget⟩ := T.unit (y % P k) (Nat.mod_lt _ T.Ppos) (by rw [T.modP3]; exact h)
    show (claim k num den).getD (U k + idx k y) 0 = _
    rw [idx_mod k y]; unfold claim
    rw [(blocks k _ _ _ _ hlt).2, hget, T.modP3]

theorem sumW_wA_claim (num den : Int) : ∀ L, sumW (wA k (claim k num den)) L = 0
  | [] => rfl
  | x :: L => by simp only [sumW, wA_claim T, sumW_wA_claim num den L]; rfl

theorem sumW_wB_claim (num den : Int) : ∀ L : List Nat, sumW (wB k (claim k num den)) L =
    den * ((L.filter (fun x => x % 3 == 2)).length : Int) - num * (L.length : Int)
  | [] => by simp [sumW]
  | y :: L => by
      simp only [sumW, wB_claim T, sumW_wB_claim num den L]
      by_cases h : y % 3 = 2 <;> simp [h, Int.mul_add] <;> omega

end

/-! ### Closing the cone: v_{n+1} - Σ μ_j v_j ≥ 0 with integer multipliers -/

def smul (a : Int) (v : List Int) : List Int := v.map (a * ·)

/-- Σ c_j · f(j) over a list of pairs (j, c_j), as a vector of length L. -/
def comb (L : Nat) (f : Nat → List Int) : List (Nat × Int) → List Int
  | [] => List.replicate L 0
  | p :: cs => List.zipWith (· + ·) (smul p.2 (f p.1)) (comb L f cs)

theorem dot_comm : ∀ a b : List Int, dot a b = dot b a
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: a, y :: b => by
      show x * y + dot a b = y * x + dot b a
      rw [dot_comm a b, Int.mul_comm]

theorem dot_smul (a : Int) : ∀ v X : List Int, dot (smul a v) X = a * dot v X
  | [], _ => by show (0 : Int) = a * 0; omega
  | _ :: _, [] => by show (0 : Int) = a * 0; omega
  | x :: v, y :: X => by
      show a * x * y + dot (smul a v) X = a * (x * y + dot v X)
      rw [dot_smul a v X, Int.mul_add, Int.mul_assoc]

theorem len_comb (L : Nat) (f : Nat → List Int) (hf : ∀ j, (f j).length = L) :
    ∀ cs, (comb L f cs).length = L
  | [] => by simp [comb]
  | p :: cs => by simp [comb, smul, hf, len_comb L f hf cs]

theorem comb_nonneg (L : Nat) (f : Nat → List Int) (hf : ∀ j, (f j).length = L) (X : List Int) :
    ∀ cs : List (Nat × Int), (∀ p ∈ cs, 0 ≤ p.2 ∧ 0 ≤ dot (f p.1) X) → 0 ≤ dot (comb L f cs) X
  | [], _ => by
      show 0 ≤ dot (List.replicate L 0) X
      rw [dot_comm, dot_zeros]; exact Int.le_refl 0
  | p :: cs, h => by
      show 0 ≤ dot (List.zipWith (· + ·) (smul p.2 (f p.1)) (comb L f cs)) X
      rw [dot_comm, dot_add _ _ _ (by simp [smul, hf, len_comb L f hf cs]), dot_comm X, dot_comm X,
        dot_smul]
      have h1 := h p (by simp)
      have h2 := comb_nonneg L f hf X cs (fun q hq => h q (by simp [hq]))
      have h3 : 0 ≤ p.2 * dot (f p.1) X := Int.mul_nonneg h1.1 h1.2
      omega

theorem close_gen (L : Nat) (f : Nat → List Int) (n : Nat) (D : Int) (hD : 0 < D)
    (cs : List (Nat × Int)) (hf : ∀ j, (f j).length = L) (hcs : ∀ p ∈ cs, p.1 ≤ n ∧ 0 ≤ p.2)
    (hres : (List.zipWith (· - ·) (smul D (f (n + 1))) (comb L f cs)).all
      (fun z => decide (0 ≤ z)) = true)
    (X : List Int) (hX : X.all (fun z => decide (0 ≤ z)) = true)
    (hall : ∀ j, j ≤ n → 0 ≤ dot (f j) X) : 0 ≤ dot (f (n + 1)) X := by
  have h1 := dot_split (smul D (f (n + 1))) (comb L f cs) X
    (by simp [smul, hf, len_comb L f hf cs])
  have h2 := dot_nonneg _ X hres hX
  have h3 := comb_nonneg L f hf X cs (fun p hp => ⟨(hcs p hp).2, hall _ (hcs p hp).1⟩)
  rw [dot_smul] at h1
  have h4 : D * 0 ≤ D * dot (f (n + 1)) X := by omega
  exact Int.le_of_mul_le_mul_left h4 hD

/-! ### The certificate theorem -/

theorem len_claim (k : Nat) (num den : Int) : (claim k num den).length = 2 * U k + 1 := by
  simp [claim, U]; omega
theorem len_Phi (k : Nat) (v : List Int) : (Phi k v).length = 2 * U k + 1 := by
  simp [Phi, U]; omega
theorem len_vs (k : Nat) (num den : Int) : ∀ j, (vs k num den j).length = 2 * U k + 1
  | 0 => len_claim k num den
  | _ + 1 => len_Phi k _

theorem Xtree_nonneg (k t : Nat) : (Xtree k t).all (fun z => decide (0 ≤ z)) = true := by
  simp [Xtree, stateOf, countRes, countMult3]

/-- **Certificate theorem (TAM 5 §3), any modulus 3^k.** If the claim functional's pullbacks
    v_0..v_n are nonnegative on the true state at level t0 ≥ 3, and
    D·v_{n+1} - Σ c_j v_j ≥ 0 coefficientwise with D > 0, c_j ≥ 0, then
    num·N_t ≤ den·b_t for every t ≥ t0. -/
theorem bound_of_certificate {k : Nat} (T : Tables k) (num den : Int) (n t0 : Nat) (ht0 : 3 ≤ t0)
    (D : Int) (hD : 0 < D) (cs : List (Nat × Int)) (hcs : ∀ p ∈ cs, p.1 ≤ n ∧ 0 ≤ p.2)
    (hres : (List.zipWith (· - ·) (smul D (vs k num den (n + 1)))
      (comb (2 * U k + 1) (vs k num den) cs)).all (fun z => decide (0 ≤ z)) = true)
    (hstart : ∀ j, j ≤ n → 0 ≤ dot (vs k num den j) (Xtree k t0)) :
    ∀ t, t0 ≤ t → num * (N t : Int) ≤ den * (b t : Int) := by
  intro t ht
  have key := cone_invariance (Xtree k) (vs k num den) n t0
    (fun t _ => Xtree_nonneg k t)
    (fun t ht j => pullback T (vs k num den j) t (by omega))
    (fun X hX hall => close_gen (2 * U k + 1) (vs k num den) n D hD cs (len_vs k num den) hcs
      hres X hX hall)
    hstart t ht 0 (Nat.zero_le _)
  have e : vs k num den 0 = claim k num den := rfl
  rw [e] at key
  unfold Xtree at key
  rw [dot_state T, sumW_wA_claim T, sumW_wB_claim T] at key
  unfold N b
  omega

/-! ## §4  Instances -/

/-! ### Modulus 81 (k = 4): q_d ≥ 1/4 for d ≥ 9 -/

theorem tables4 : Tables 4 where
  Ppos := by decide
  modP3 := by intro x; show x % 81 % 3 = x % 3; omega
  dbl := by intro y; show 2 * (y % 81) % 81 = 2 * y % 81; omega
  unit := by decide
  ea := by decide
  eb := by decide
  odd := by
    intro x hx
    have tbl : ∀ m, m < 243 → m % 3 = 2 →
        (dead 4 (m % 81) = true → (2 * m - 1) / 3 % 3 = 0) ∧
        (dead 4 (m % 81) = false → (2 * m - 1) / 3 % 3 ≠ 0 ∧
          ((2 * m - 1) / 3 % 81 = c 4 (m % 81) ∨ (2 * m - 1) / 3 % 81 = c 4 (m % 81) + 27 ∨
           (2 * m - 1) / 3 % 81 = c 4 (m % 81) + 54)) := by decide
    have h := tbl (x % 243) (Nat.mod_lt _ (by decide)) (by omega)
    rw [show x % 243 % 81 = x % 81 by omega,
      show (2 * (x % 243) - 1) / 3 % 3 = (2 * x - 1) / 3 % 3 by omega,
      show (2 * (x % 243) - 1) / 3 % 81 = (2 * x - 1) / 3 % 81 by omega] at h
    refine ⟨h.1, fun hd => ⟨(h.2 hd).1, ?_⟩⟩
    show (2 * x - 1) / 3 % 81 ∈ [c 4 (x % 81), c 4 (x % 81) + 27, c 4 (x % 81) + 54]
    simp only [List.mem_cons, List.mem_nil_iff, or_false]
    exact (h.2 hd).2

/-- Certificate "q >= 1/4 (mod 81)": n = 14, μ = {1: 3/7, 3: 1/7, 5: 2/7, 6: 1/7} (× 7). -/
theorem cert81_res : (List.zipWith (· - ·) (smul 7 (vs 4 1 4 15))
    (comb (2 * U 4 + 1) (vs 4 1 4) [(1, 3), (3, 1), (5, 2), (6, 1)])).all
    (fun z => decide (0 ≤ z)) = true := by decide

theorem cert81_start : ∀ j, j ≤ 14 → 0 ≤ dot (vs 4 1 4 j) (Xtree 4 9) := by decide

/-- **q_d ≥ 1/4 for every d ≥ 9.** -/
theorem q_ge_one_quarter : ∀ d, 9 ≤ d → N d ≤ 4 * b d := by
  intro d hd
  have := bound_of_certificate tables4 1 4 14 9 (by decide) 7 (by decide)
    [(1, 3), (3, 1), (5, 2), (6, 1)] (by decide) cert81_res cert81_start d hd
  omega

/-! ### Cross-checks: modulus 9 (q ≥ 1/7) and modulus 27 (q ≥ 1/6, independently of TAM 8) -/

theorem tables2 : Tables 2 where
  Ppos := by decide
  modP3 := by intro x; show x % 9 % 3 = x % 3; omega
  dbl := by intro y; show 2 * (y % 9) % 9 = 2 * y % 9; omega
  unit := by decide
  ea := by decide
  eb := by decide
  odd := by
    intro x hx
    have tbl : ∀ m, m < 27 → m % 3 = 2 →
        (dead 2 (m % 9) = true → (2 * m - 1) / 3 % 3 = 0) ∧
        (dead 2 (m % 9) = false → (2 * m - 1) / 3 % 3 ≠ 0 ∧
          ((2 * m - 1) / 3 % 9 = c 2 (m % 9) ∨ (2 * m - 1) / 3 % 9 = c 2 (m % 9) + 3 ∨
           (2 * m - 1) / 3 % 9 = c 2 (m % 9) + 6)) := by decide
    have h := tbl (x % 27) (Nat.mod_lt _ (by decide)) (by omega)
    rw [show x % 27 % 9 = x % 9 by omega,
      show (2 * (x % 27) - 1) / 3 % 3 = (2 * x - 1) / 3 % 3 by omega,
      show (2 * (x % 27) - 1) / 3 % 9 = (2 * x - 1) / 3 % 9 by omega] at h
    refine ⟨h.1, fun hd => ⟨(h.2 hd).1, ?_⟩⟩
    show (2 * x - 1) / 3 % 9 ∈ [c 2 (x % 9), c 2 (x % 9) + 3, c 2 (x % 9) + 6]
    simp only [List.mem_cons, List.mem_nil_iff, or_false]
    exact (h.2 hd).2

theorem tables3 : Tables 3 where
  Ppos := by decide
  modP3 := by intro x; show x % 27 % 3 = x % 3; omega
  dbl := by intro y; show 2 * (y % 27) % 27 = 2 * y % 27; omega
  unit := by decide
  ea := by decide
  eb := by decide
  odd := by
    intro x hx
    have tbl : ∀ m, m < 81 → m % 3 = 2 →
        (dead 3 (m % 27) = true → (2 * m - 1) / 3 % 3 = 0) ∧
        (dead 3 (m % 27) = false → (2 * m - 1) / 3 % 3 ≠ 0 ∧
          ((2 * m - 1) / 3 % 27 = c 3 (m % 27) ∨ (2 * m - 1) / 3 % 27 = c 3 (m % 27) + 9 ∨
           (2 * m - 1) / 3 % 27 = c 3 (m % 27) + 18)) := by decide
    have h := tbl (x % 81) (Nat.mod_lt _ (by decide)) (by omega)
    rw [show x % 81 % 27 = x % 27 by omega,
      show (2 * (x % 81) - 1) / 3 % 3 = (2 * x - 1) / 3 % 3 by omega,
      show (2 * (x % 81) - 1) / 3 % 27 = (2 * x - 1) / 3 % 27 by omega] at h
    refine ⟨h.1, fun hd => ⟨(h.2 hd).1, ?_⟩⟩
    show (2 * x - 1) / 3 % 27 ∈ [c 3 (x % 27), c 3 (x % 27) + 9, c 3 (x % 27) + 18]
    simp only [List.mem_cons, List.mem_nil_iff, or_false]
    exact (h.2 hd).2

/-- Certificate "q >= 1/7 (mod 9)": n = 12, μ = {1: 1/10, 6: 1/10, 7: 29/40, 8: 3/40} (× 40). -/
theorem q_ge_one_seventh : ∀ d, 9 ≤ d → N d ≤ 7 * b d := by
  intro d hd
  have := bound_of_certificate tables2 1 7 12 9 (by decide) 40 (by decide)
    [(1, 4), (6, 4), (7, 29), (8, 3)] (by decide) (by decide) (by decide) d hd
  omega

/-- Certificate "q >= 1/6 (mod 27)": n = 7, μ = {2: 1}. Same result as TAM 8 + TAM9Hpull,
    rederived through the general-modulus proof. -/
theorem q_ge_one_sixth' : ∀ d, 9 ≤ d → N d ≤ 6 * b d := by
  intro d hd
  have := bound_of_certificate tables3 1 6 7 9 (by decide) 1 (by decide)
    [(2, 1)] (by decide) (by decide) (by decide) d hd
  omega

end TAM9

#print axioms TAM9.pullback
#print axioms TAM9.bound_of_certificate
#print axioms TAM9.q_ge_one_quarter
#print axioms TAM9.q_ge_one_seventh
#print axioms TAM9.q_ge_one_sixth'
