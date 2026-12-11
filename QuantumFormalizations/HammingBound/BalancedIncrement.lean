module

public import Std.Tactic

@[expose] public section

/-!
# Equal-radius Hamming-ball increments

Source: Yu-Xuan Zhang and Jing-Ling Chen, *The Quantum Hamming Bound in
Arbitrary Local Dimension*, [arXiv:2606.22538v2](https://arxiv.org/html/2606.22538v2),
Eq. (12) and its supplemental proof.

The alphabet size is written `k+2`. Each Boolean records whether the two
center letters differ in that coordinate. The two integer budgets count the
number of mismatching coordinates from each center and are allowed to be
negative for the recurrence.
-/
namespace QuantumFormalizations.HammingBound

/-- One-coordinate update. A common center has 1 letter matching both
and `k+1` matching neither; distinct centers have 1 letter matching each
and `k` matching neither. -/
def step (k : Nat) (different : Bool) (F : Int → Int → Int) (a b : Int) : Int :=
  if different then F (a-1) b + F a (b-1) + (k : Int) * F (a-1) (b-1)
  else F a b + ((k : Int) + 1) * F (a-1) (b-1)

/-- Repeated coordinate update. -/
def walk (k : Nat) (F : Int → Int → Int) (positions : List Bool) (a b : Int) : Int :=
  match positions with
  | [] => F a b
  | different :: rest => step k different (walk k F rest) a b

/-- Counts words whose distances to the centers are at most the two budgets. -/
def ballCount (k : Nat) :=
  walk k (fun a b => if 0 ≤ a ∧ 0 ≤ b then 1 else 0)

/-- Counts words with two specified exact distances. Equivalently, this is the
bivariate coefficient table for the factors `1+(k+1)uv` and `u+v+kuv`. -/
def exactCount (k : Nat) :=
  walk k (fun a b => if a = 0 ∧ b = 0 then 1 else 0)

/-- One mismatch pair for each of the `k+2` letters. Repeated pairs count
distinct letters with identical mismatch patterns. The first two letters can
be chosen as the two center letters, or as the common center and one other. -/
def letterProfiles (k : Nat) (different : Bool) : List (Int × Int) :=
  if different then (1,0) :: (0,1) :: List.replicate k (1,1)
  else (0,0) :: (1,1) :: List.replicate k (1,1)

/-- Enumerate the two distances once for each word, retaining multiplicity. -/
def wordProfiles (k : Nat) : List Bool → List (Int × Int)
  | [] => [(0,0)]
  | d :: rest =>
    (letterProfiles k d).flatMap (fun i =>
      (wordProfiles k rest).map (fun j => (i.1 + j.1, i.2 + j.2)))

private theorem sum_replicate_nat_local (k a : Nat) :
    (List.replicate k a).sum = k * a := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, List.sum_cons, ih, Nat.succ_mul, Nat.add_comm]

/-- An explicit enumeration interpretation of the weighted recurrence, even
for an arbitrary Boolean test of the two remaining budgets. -/
theorem walk_countP (k : Nat) (accept : Int → Int → Bool) (positions : List Bool)
    (a b : Int) :
    walk k (fun x y => if accept x y then 1 else 0) positions a b =
    ((wordProfiles k positions).countP (fun z => accept (a-z.1) (b-z.2)) : Int) := by
  induction positions generalizing a b with
  | nil => cases h : accept a b <;> simp [walk, wordProfiles, h]
  | cons d rest ih =>
    rw [wordProfiles, List.countP_flatMap]
    have h (i : Int × Int) :
        List.countP (fun z : Int × Int => accept (a-z.1) (b-z.2))
            (List.map (fun j : Int × Int => (i.1+j.1,i.2+j.2)) (wordProfiles k rest)) =
        List.countP (fun z : Int × Int => accept (a-i.1-z.1) (b-i.2-z.2))
            (wordProfiles k rest) := by
      rw [List.countP_map]
      congr 1
      funext z
      dsimp [Function.comp]
      rw [Int.sub_sub, Int.sub_sub]
    change walk k (fun x y => if accept x y then 1 else 0) (d :: rest) a b =
      (((letterProfiles k d).map (fun i => List.countP
        (fun z : Int × Int => accept (a-z.1) (b-z.2))
        ((wordProfiles k rest).map (fun j => (i.1+j.1,i.2+j.2))))).sum : Int)
    simp only [h]
    cases d <;>
      simp only [walk, step, letterProfiles, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.map_replicate, List.sum_cons, sum_replicate_nat_local,
        Int.natCast_add, Int.natCast_mul, Int.sub_zero, Int.add_mul, Int.one_mul] <;>
      simp only [ih] <;> omega

/-- The cumulative count is the number of words whose two distances are
bounded by the corresponding radii. -/
theorem ballCount_eq_countP (k : Nat) (positions : List Bool) (a b : Int) :
    ballCount k positions a b =
      ((wordProfiles k positions).countP (fun z => decide (z.1 ≤ a ∧ z.2 ≤ b)) : Int) := by
  have h := walk_countP k (fun x y => decide (0 ≤ x ∧ 0 ≤ y)) positions a b
  simp only [decide_eq_true_eq] at h
  rw [ballCount, h]
  congr 1
  apply List.countP_congr
  intro z _
  simp only [decide_eq_true_eq]
  omega

/-- The exact coefficient counts the words on the two shells. -/
theorem exactCount_eq_countP (k : Nat) (positions : List Bool) (a b : Int) :
    exactCount k positions a b =
      ((wordProfiles k positions).countP (fun z => decide (z.1 = a ∧ z.2 = b)) : Int) := by
  have h := walk_countP k (fun x y => decide (x = 0 ∧ y = 0)) positions a b
  simp only [decide_eq_true_eq] at h
  rw [exactCount, h]
  congr 1
  apply List.countP_congr
  intro z _
  simp only [decide_eq_true_eq]
  omega

/-- The mixed backward difference selects the corner of a cumulative count. -/
def corner (F : Int → Int → Int) (a b : Int) : Int :=
  F a b - F (a-1) b - F a (b-1) + F (a-1) (b-1)

private theorem step_false_sub_true (k : Nat) (F : Int → Int → Int) (a b : Int) :
    step k false F a b - step k true F a b = corner F a b := by
  simp [step, corner, Int.add_mul]
  omega

private theorem corner_step (k : Nat) (d : Bool) (F : Int → Int → Int) (a b : Int) :
    corner (step k d F) a b = step k d (corner F) a b := by
  cases d <;>
    simp only [step, Bool.false_eq_true, ↓reduceIte, corner, Int.mul_sub, Int.mul_add] <;> omega

private theorem step_sub (k : Nat) (d : Bool) (F G : Int → Int → Int) (a b : Int) :
    step k d F a b - step k d G a b =
      step k d (fun x y => F x y - G x y) a b := by
  cases d <;>
    simp only [step, Bool.false_eq_true, ↓reduceIte, Int.mul_sub] <;> omega

private theorem corner_empty (a b : Int) :
    corner (fun x y => if 0 ≤ x ∧ 0 ≤ y then 1 else 0) a b =
      if a = 0 ∧ b = 0 then 1 else 0 := by
  simp only [corner]
  split <;> split <;> split <;> split <;> split <;> omega

theorem corner_ballCount (k : Nat) (positions : List Bool) (a b : Int) :
    corner (ballCount k positions) a b = exactCount k positions a b := by
  induction positions generalizing a b with
  | nil => exact corner_empty a b
  | cons d positions ih =>
    change corner (step k d (ballCount k positions)) a b =
      step k d (exactCount k positions) a b
    rw [corner_step]
    have h : corner (ballCount k positions) = exactCount k positions := by
      funext x y
      exact ih x y
    rw [h]

/-- Changing one coincident center letter into a differing letter reduces the
intersection by the number of words that attain **both** budgets on the
remaining coordinates. Works with unequal radii and arbitrary alphabet size. -/
theorem balanced_increment_at (k : Nat) (pre post : List Bool) (a b : Int) :
    ballCount k (pre ++ false :: post) a b - ballCount k (pre ++ true :: post) a b =
      exactCount k (pre ++ post) a b := by
  induction pre generalizing a b with
  | nil =>
    change step k false (ballCount k post) a b - step k true (ballCount k post) a b =
      exactCount k post a b
    rw [step_false_sub_true, corner_ballCount]
  | cons d pre ih =>
    change step k d (ballCount k (pre ++ false :: post)) a b -
        step k d (ballCount k (pre ++ true :: post)) a b =
      step k d (exactCount k (pre ++ post)) a b
    rw [step_sub]
    have h : (fun x y =>
        ballCount k (pre ++ false :: post) x y - ballCount k (pre ++ true :: post) x y) =
        exactCount k (pre ++ post) := by
      funext x y
      exact ih x y
    rw [h]

theorem eq12_qutrit (s m t : Nat) :
    ballCount 7 (List.replicate s true ++ false :: List.replicate m false) t t -
      ballCount 7 (List.replicate s true ++ true :: List.replicate m false) t t =
    exactCount 7 (List.replicate s true ++ List.replicate m false) t t :=
  balanced_increment_at 7 (List.replicate s true) (List.replicate m false) t t

/-- Intersection monotonicity for a single coordinate change. -/
theorem ballCount_mono_at (k : Nat) (pre post : List Bool) (a b : Int) :
    ballCount k (pre ++ true :: post) a b ≤ ballCount k (pre ++ false :: post) a b := by
  have h := balanced_increment_at k pre post a b
  rw [exactCount_eq_countP] at h
  omega

/-- The unequal-radius identity, stated entirely in terms of explicit word counts. -/
theorem balanced_increment_counts (k : Nat) (pre post : List Bool) (a b : Int) :
    ((wordProfiles k (pre ++ false :: post)).countP
        (fun z => decide (z.1 ≤ a ∧ z.2 ≤ b)) : Int) -
      ((wordProfiles k (pre ++ true :: post)).countP
        (fun z => decide (z.1 ≤ a ∧ z.2 ≤ b)) : Int) =
      ((wordProfiles k (pre ++ post)).countP
        (fun z => decide (z.1 = a ∧ z.2 = b)) : Int) := by
  simpa only [ballCount_eq_countP, exactCount_eq_countP] using
    balanced_increment_at k pre post a b

private theorem mismatches_local (k : Nat) (d : Bool) (z : Int × Int)
    (h : z ∈ letterProfiles k d) : (if d then 1 else 0) ≤ z.1 + z.2 := by
  cases d <;>
    simp only [letterProfiles, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.mem_replicate] at h <;>
    rcases h with h | h | ⟨_,h⟩ <;> subst z <;> decide

/-- Triangle inequality, expressed directly on the enumerated distance pairs. -/
theorem centerSeparation_le_distanceSum (k : Nat) (positions : List Bool)
    (z : Int × Int) (hz : z ∈ wordProfiles k positions) :
    (positions.countP id : Int) ≤ z.1 + z.2 := by
  induction positions generalizing z with
  | nil =>
    simp only [wordProfiles, List.mem_cons, List.not_mem_nil, or_false] at hz
    subst z
    decide
  | cons d rest ih =>
    simp only [wordProfiles, List.mem_flatMap, List.mem_map] at hz
    obtain ⟨i,hi,j,hj,rfl⟩ := hz
    have h₁ := mismatches_local k d i hi
    have h₂ := ih j hj
    cases d <;>
      simp only [id, List.countP_cons, Bool.false_eq_true, ↓reduceIte, Int.natCast_add] at h₁ ⊢ <;>
      omega

/-- Disjointness of the two balls when separation exceeds the sum of radii. -/
theorem ballCount_eq_zero_of_separated (k : Nat) (positions : List Bool)
    (a b : Int) (h : a + b < (positions.countP id : Int)) :
    ballCount k positions a b = 0 := by
  rw [ballCount_eq_countP]
  have hc : List.countP (fun z : Int × Int => decide (z.1 ≤ a ∧ z.2 ≤ b))
      (wordProfiles k positions) = 0 := by
    apply List.countP_eq_zero.mpr
    intro z hz
    have ht := centerSeparation_le_distanceSum k positions z hz
    simp only [decide_eq_true_eq]
    omega
  rw [hc]
  rfl

/-- Canonical intersection at word length `n` and center separation `s`.
The intended domain is `s ≤ n`. -/
def intersection (k n s : Nat) (a b : Int) : Int :=
  ballCount k (List.replicate s true ++ List.replicate (n-s) false) a b

/-- Balanced coefficient after omitting the one changed coordinate. -/
def balancedCoefficient (k n s : Nat) (a b : Int) : Int :=
  exactCount k (List.replicate s true ++ List.replicate (n-s-1) false) a b

private theorem replicate_succ_end_local (d : Bool) (s : Nat) :
    List.replicate (s+1) d = List.replicate s d ++ [d] := by
  induction s with
  | zero => rfl
  | succ s ih =>
    change d :: List.replicate (s+1) d = d :: (List.replicate s d ++ [d])
    rw [ih]

/-- Equation (12) in length/separation form, generalizing to every alphabet
size and to unequal radii. -/
theorem intersection_sub_succ (k n s : Nat) (a b : Int) (h : s < n) :
    intersection k n s a b - intersection k n (s+1) a b =
      balancedCoefficient k n s a b := by
  unfold intersection balancedCoefficient
  have h₁ : n - s = (n - s - 1) + 1 := by omega
  have h₂ : n - (s+1) = n - s - 1 := by omega
  have h₃ : List.replicate (n-s) false = false :: List.replicate (n-s-1) false := by
    conv => lhs; rw [h₁]
    rfl
  rw [h₃, replicate_succ_end_local true s, List.append_assoc, h₂]
  exact balanced_increment_at k (List.replicate s true)
    (List.replicate (n-s-1) false) a b

theorem intersection_eq_zero_of_separated (k n s : Nat) (a b : Int) (h : a+b < s) :
    intersection k n s a b = 0 := by
  apply ballCount_eq_zero_of_separated
  simpa [List.countP_append, List.countP_replicate] using h

/-- A finite telescoping identity for balanced coefficients, with no
assumptions on the sign of the budgets. -/
theorem intersection_telescope (k n s len : Nat) (a b : Int) (h : s+len ≤ n) :
    intersection k n s a b - intersection k n (s+len) a b =
      ((List.range' s len).map (fun j => balancedCoefficient k n j a b)).sum := by
  induction len generalizing s with
  | zero => simp
  | succ len ih =>
    have h₁ := intersection_sub_succ k n s a b (by omega : s < n)
    have h₂ := ih (s+1) (by omega : (s+1)+len ≤ n)
    have hs : s + (len+1) = s+1+len := by omega
    simp only [List.range'_succ, List.map_cons, List.sum_cons, hs]
    omega

/-- Equation (13), in the standard setup `s ≤ 2t+1 ≤ n`. The last
shell is zero, so summing balanced increments recovers the intersection. -/
theorem eq13_overlapSum (k n s t : Nat) (hs : s ≤ 2*t+1) (hn : 2*t+1 ≤ n) :
    intersection k n s t t =
      ((List.range' s (2*t+1-s)).map (fun j => balancedCoefficient k n j t t)).sum := by
  have hh : s+(2*t+1-s) = 2*t+1 := by omega
  have h := intersection_telescope k n s (2*t+1-s) t t (by omega)
  rw [hh, intersection_eq_zero_of_separated k n (2*t+1) t t (by omega), Int.sub_zero] at h
  exact h

#print axioms QuantumFormalizations.HammingBound.intersection_sub_succ
#print axioms QuantumFormalizations.HammingBound.eq13_overlapSum
#print axioms QuantumFormalizations.HammingBound.balanced_increment_counts
#print axioms QuantumFormalizations.HammingBound.eq12_qutrit
end QuantumFormalizations.HammingBound
