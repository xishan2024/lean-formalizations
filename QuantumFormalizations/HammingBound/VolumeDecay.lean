module

public import QuantumFormalizations.HammingBound.InitialRatios
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-! Weighted Hamming shell comparison underlying (S46). Here `b = Q-1`.
The definition below is the binomial-sum presentation of the Hamming ball. -/
namespace QuantumFormalizations.HammingBound

open scoped BigOperators

def binomialWeight (b n j : ℕ) : ℕ := n.choose j * b^j

def binomialVolume (b n j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (j+1), binomialWeight b n i

theorem binomialWeight_succ_mul (b n j : ℕ) :
    binomialWeight b n (j+1) * (j+1) =
      binomialWeight b n j * b * (n-j) := by
  unfold binomialWeight
  rw [pow_succ]
  calc
    n.choose (j+1) * (b^j*b) * (j+1) =
      (n.choose (j+1) * (j+1)) * (b^j*b) := by ac_rfl
    _ = _ := by rw [Nat.choose_succ_right_eq]; ac_rfl

/-- The last-shell comparison, valid with any integer ratio multiplier. -/
theorem binomialWeight_lower (b n j c : ℕ) (h : c * (j+1) ≤ n-j) :
    c*b*binomialWeight b n j ≤ binomialWeight b n (j+1) := by
  have hmul := Nat.mul_le_mul_left (binomialWeight b n j * b) h
  rw [← binomialWeight_succ_mul] at hmul
  have hleft :
      (binomialWeight b n j*b) * (c*(j+1)) =
        (c*b*binomialWeight b n j) * (j+1) := by ac_rfl
  rw [hleft] at hmul
  exact Nat.le_of_mul_le_mul_right hmul (by omega)

theorem binomialVolume_succ_head (b n j : ℕ) :
    binomialVolume b n (j+1) =
      (∑ i ∈ Finset.range (j+1), binomialWeight b n (i+1)) + 1 := by
  unfold binomialVolume
  rw [show j + 1 + 1 = (j+1).succ by rfl, Finset.sum_range_succ']
  simp [binomialWeight]

/-- The volume-over-volume comparison used as (S46), cleared of denominators.
The bound on n guarantees the pointwise adjacent-weight comparison through
radius j+1. In particular c=3 applies at the critical lengths in (S151)-(S152).
-/
theorem binomialVolume_decay (b n j c : ℕ)
    (h : c*(j+1)+j ≤ n) :
    (c*b) * binomialVolume b n j ≤ binomialVolume b n (j+1) := by
  rw [binomialVolume_succ_head]
  calc
    _ = ∑ i ∈ Finset.range (j+1), c*b*binomialWeight b n i := by
      rw [binomialVolume, Finset.mul_sum]
    _ ≤ ∑ i ∈ Finset.range (j+1), binomialWeight b n (i+1) := by
      refine Finset.sum_le_sum ?_
      intro i hi
      have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hc := Nat.mul_le_mul_left c (show i+1 ≤ j+1 by omega)
      exact binomialWeight_lower b n i c (by omega)
    _ ≤ _ := by omega

theorem binomialVolume_zero (b n : ℕ) : binomialVolume b n 0 = 1 := by
  simp [binomialVolume, binomialWeight]

theorem binomialVolume_zero_length (b j : ℕ) : binomialVolume b 0 j = 1 := by
  cases j with
  | zero => exact binomialVolume_zero _ _
  | succ j =>
    rw [binomialVolume_succ_head]
    simp [binomialWeight]

theorem binomialVolume_succ_length (b n j : ℕ) :
    binomialVolume b (n+1) (j+1) =
      binomialVolume b n (j+1) + b * binomialVolume b n j := by
  rw [binomialVolume_succ_head b (n+1) j, binomialVolume_succ_head b n j]
  have h (i : ℕ) :
      binomialWeight b (n+1) (i+1) =
        binomialWeight b n (i+1) + b * binomialWeight b n i := by
    unfold binomialWeight
    rw [Nat.choose_succ_succ', pow_succ]
    ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, binomialVolume]
  ac_rfl

theorem alignedVolume_neg (k n : ℕ) (a : ℤ) (ha : a < 0) :
    alignedVolume k n a = 0 := by
  induction n generalizing a with
  | zero => simp [alignedVolume, lloydAt, distanceMask, lloyd, not_le_of_gt ha]
  | succ n ih =>
    rw [alignedVolume_succ, ih _ ha, ih _ (by omega)]
    simp

theorem alignedVolume_zero (k n : ℕ) : alignedVolume k n 0 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [alignedVolume_succ, ih, alignedVolume_neg _ _ _ (by omega)]
    simp

/-- Identify the recursive, signed-budget ball on natural radii with its
closed binomial-sum presentation. -/
theorem alignedVolume_eq_binomialVolume (k n j : ℕ) :
    alignedVolume k n (j:ℤ) = (binomialVolume (k+1) n j : ℤ) := by
  induction n generalizing j with
  | zero =>
    rw [binomialVolume_zero_length]
    simp [alignedVolume, lloydAt, distanceMask, lloyd]
  | succ n ih =>
    cases j with
    | zero =>
      simpa [binomialVolume_zero] using alignedVolume_zero k (n+1)
    | succ j =>
      rw [alignedVolume_succ, binomialVolume_succ_length]
      push_cast
      rw [show (j:ℤ)+1-1 = (j:ℤ) by omega, ← Int.natCast_succ j, ih (j+1), ih j]

/-- (S46) directly for the recursive Hamming ball. -/
theorem alignedVolume_decay_critical (k n j : ℕ) (h : 4*j+3 ≤ n) :
    3 * ((k:ℤ)+1) * alignedVolume k n (j:ℤ) ≤
      alignedVolume k n ((j+1:ℕ):ℤ) := by
  rw [alignedVolume_eq_binomialVolume, alignedVolume_eq_binomialVolume]
  have h₀ := binomialVolume_decay (k+1) n j 3 (by omega)
  exact_mod_cast h₀

#print axioms QuantumFormalizations.HammingBound.alignedVolume_decay_critical
#print axioms QuantumFormalizations.HammingBound.binomialVolume_decay
end QuantumFormalizations.HammingBound
