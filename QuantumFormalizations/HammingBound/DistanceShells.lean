module

public import QuantumFormalizations.HammingBound.CoordinateSymmetry

@[expose] public section

/-! Distance parametrization of the Hamming scheme and the exact first
two overlap shells in Zhang–Chen, arXiv:2606.22538v2 (S149)–(S150).
-/
namespace QuantumFormalizations.HammingBound

def distanceMask (n s : Nat) : List Bool :=
  List.replicate s true ++ List.replicate (n-s) false

private theorem count_true_add_false (xs : List Bool) :
    xs.count true + xs.count false = xs.length := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    cases b <;> simp [List.count_cons] <;> omega

theorem perm_distanceMask (xs : List Bool) : xs.Perm (distanceMask xs.length (xs.count true)) := by
  have h : xs.length - xs.count true = xs.count false := by
    have := count_true_add_false xs
    omega
  apply List.perm_iff_count.mpr
  intro b
  cases b <;> simp [distanceMask, h, List.count_append, List.count_replicate]

def lloydAt (k n s : Nat) (a : Int) : Int := lloyd k (distanceMask n s) a

def overlapAt (k n s : Nat) (a b : Int) : Int := ballCount k (distanceMask n s) a b

theorem lloyd_eq_lloydAt (k : Nat) (xs : List Bool) (a : Int) :
    lloyd k xs a = lloydAt k xs.length (xs.count true) a :=
  lloyd_perm k (perm_distanceMask xs) a

theorem ballCount_eq_overlapAt (k : Nat) (xs : List Bool) (a b : Int) :
    ballCount k xs a b = overlapAt k xs.length (xs.count true) a b :=
  ballCount_perm k (perm_distanceMask xs) a b

/-- Eq. (3), with the Lloyd and overlap factors depending on length and distance. -/
theorem transform_lloydAt_product (k : Nat) (ds : List Bool) (a b : Int) :
    weightedTransform k ds
        (fun z => lloydAt k z.length (z.count true) a * lloydAt k z.length (z.count true) b) =
      ((k:Int)+2)^ds.length * overlapAt k ds.length (ds.count true) a b := by
  simp only [← lloyd_eq_lloydAt, ← ballCount_eq_overlapAt]
  exact transform_lloyd_product k ds a b

def alignedVolume (k n : Nat) (a : Int) : Int := lloydAt k n 0 a

private theorem min_sub_one (a b : Int) :
    min (a-1) (b-1) = min a b - 1 := by
  simp only [min_def]
  split <;> split <;> omega

theorem ballCount_aligned (k n : Nat) (a b : Int) :
    ballCount k (List.replicate n false) a b = alignedVolume k n (min a b) := by
  simp only [alignedVolume, lloydAt, distanceMask, List.replicate_zero, List.nil_append, Nat.sub_zero]
  induction n generalizing a b with
  | zero =>
    simp only [List.replicate_zero, ballCount, walk, lloyd]
    have h : 0 ≤ min a b ↔ 0 ≤ a ∧ 0 ≤ b := by
      simp only [min_def]
      split <;> omega
    simp only [h]
  | succ n ih =>
    simp only [List.replicate_succ, ballCount, walk, step, Bool.false_eq_true, ↓reduceIte, lloyd, nonzeroWeight]
    change ballCount k (List.replicate n false) a b +
      ((k:Int)+1) * ballCount k (List.replicate n false) (a-1) (b-1) = _
    rw [ih a b, ih (a-1) (b-1), min_sub_one]

/-- (S149) at any dimension, length and radius, with one distinct center coordinate. -/
theorem overlapAt_one (k n : Nat) (a : Int) :
    overlapAt k (n+1) 1 a a = ((k:Int)+2) * alignedVolume k n (a-1) := by
  simp only [overlapAt, distanceMask, Nat.add_sub_cancel, List.replicate_succ, List.replicate_zero, List.nil_append,
    List.cons_append, ballCount, walk, step, ↓reduceIte]
  change ballCount k (List.replicate n false) (a-1) a +
    ballCount k (List.replicate n false) a (a-1) +
      (k:Int) * ballCount k (List.replicate n false) (a-1) (a-1) = _
  simp only [ballCount_aligned, min_eq_left (show a-1≤a by omega),
    min_eq_right (show a-1≤a by omega), min_self]
  ring

/-- (S150), with a signed radius allowing the same zero convention at small radius. -/
theorem overlapAt_two (k n : Nat) (a : Int) :
    overlapAt k (n+2) 2 a a = 2 * alignedVolume k n (a-1) +
      (((k:Int)+2)^2-2) * alignedVolume k n (a-2) := by
  simp only [overlapAt, distanceMask, Nat.add_sub_cancel, List.replicate_succ, List.replicate_zero, List.nil_append,
    List.cons_append, ballCount, walk, step, ↓reduceIte]
  change
    (ballCount k (List.replicate n false) (a-1-1) a +
      ballCount k (List.replicate n false) (a-1) (a-1) +
      (k:Int) * ballCount k (List.replicate n false) (a-1-1) (a-1)) +
    (ballCount k (List.replicate n false) (a-1) (a-1) +
      ballCount k (List.replicate n false) a (a-1-1) +
      (k:Int) * ballCount k (List.replicate n false) (a-1) (a-1-1)) +
    (k:Int) * (ballCount k (List.replicate n false) (a-1-1) (a-1) +
      ballCount k (List.replicate n false) (a-1) (a-1-1) +
      (k:Int) * ballCount k (List.replicate n false) (a-1-1) (a-1-1)) = _
  rw [show a-1-1 = a-2 by omega]
  simp only [ballCount_aligned, min_self,
    min_eq_left (show a-2≤a by omega), min_eq_right (show a-2≤a by omega),
    min_eq_left (show a-2≤a-1 by omega), min_eq_right (show a-2≤a-1 by omega)]
  ring

#print axioms QuantumFormalizations.HammingBound.transform_lloydAt_product
#print axioms QuantumFormalizations.HammingBound.overlapAt_one
#print axioms QuantumFormalizations.HammingBound.overlapAt_two

end QuantumFormalizations.HammingBound
