module

public import QuantumFormalizations.HammingBound.Fourier
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Coordinate invariance of the Lloyd response and the intersection
recurrence in Zhang–Chen, arXiv:2606.22538v2. The usual Lloyd shift is
obtained by removing one marked coordinate. -/

namespace QuantumFormalizations.HammingBound

theorem lloyd_perm (k : Nat) {xs ys : List Bool} (h : xs.Perm ys) (a : Int) :
    lloyd k xs a = lloyd k ys a := by
  induction h generalizing a with
  | nil => rfl
  | cons x h ih => simp only [lloyd, ih]
  | swap x y zs =>
    simp only [lloyd]
    ring
  | trans h₁ h₂ ih₁ ih₂ => exact (ih₁ a).trans (ih₂ a)

theorem walk_perm (k : Nat) (F : Int → Int → Int) {xs ys : List Bool} (h : xs.Perm ys)
    (a b : Int) : walk k F xs a b = walk k F ys a b := by
  induction h generalizing a b with
  | nil => rfl
  | cons x h ih =>
    cases x <;> simp only [walk, step, Bool.false_eq_true, ↓reduceIte, ih]
  | swap x y zs =>
    cases x <;> cases y <;>
      simp only [walk, step, Bool.false_eq_true, ↓reduceIte] <;> ring
  | trans h₁ h₂ ih₁ ih₂ => exact (ih₁ a b).trans (ih₂ a b)

theorem ballCount_perm (k : Nat) {xs ys : List Bool} (h : xs.Perm ys) (a b : Int) :
    ballCount k xs a b = ballCount k ys a b := walk_perm k _ h a b

/-- The shell response is the difference of successive cumulative responses. -/
def shellResponse (k : Nat) (xs : List Bool) (a : Int) : Int :=
  lloyd k xs a - lloyd k xs (a-1)

theorem lloyd_marked_eq_shell (k : Nat) (xs : List Bool) (a : Int) :
    lloyd k (true :: xs) a = shellResponse k xs a := by
  simp [lloyd, nonzeroWeight, shellResponse, sub_eq_add_neg]

theorem lloyd_shift_of_perm (k : Nat) {xs ys : List Bool} (h : xs.Perm (true :: ys))
    (a : Int) : lloyd k xs a = shellResponse k ys a :=
  (lloyd_perm k h a).trans (lloyd_marked_eq_shell k ys a)

#print axioms QuantumFormalizations.HammingBound.walk_perm
#print axioms QuantumFormalizations.HammingBound.lloyd_shift_of_perm

end QuantumFormalizations.HammingBound
