module
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

@[expose] public section
namespace HammingKernelVolume
open scoped BigOperators

def weight (b n j : ℕ) : ℕ := n.choose j * b ^ j

def volumeLoop (b n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | m + 1, j, w => w + volumeLoop b n m (j+1) (w*(n-j)*b/(j+1))

theorem next_weight (b n j : ℕ) :
    weight b n j * (n-j) * b / (j+1) = weight b n (j+1) := by
  have h : weight b n (j+1) * (j+1) = weight b n j * (n-j) * b := by
    unfold weight
    rw [pow_succ]
    calc
      _ = (n.choose (j+1) * (j+1)) * b^j * b := by ring
      _ = _ := by rw [Nat.choose_succ_right_eq]; ring
  rw [← h, Nat.mul_div_cancel _ (Nat.succ_pos _)]

theorem volumeLoop_eq (b n m j : ℕ) :
    volumeLoop b n m j (weight b n j) =
      ∑ i ∈ Finset.range m, weight b n (j+i) := by
  induction m generalizing j with
  | zero => simp [volumeLoop]
  | succ m ih =>
    rw [volumeLoop, next_weight, ih, Finset.sum_range_succ']
    simp only [Nat.add_zero]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [show (j+1)+i = j+(i+1) by omega]

theorem volume_eq (b n t : ℕ) :
    volumeLoop b n (t+1) 0 1 = ∑ i ∈ Finset.range (t+1), weight b n i := by
  simpa [weight] using volumeLoop_eq b n (t+1) 0

#print axioms volume_eq
end HammingKernelVolume
