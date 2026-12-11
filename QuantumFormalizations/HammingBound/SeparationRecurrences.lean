module

public import QuantumFormalizations.HammingBound.LengthRecurrences

@[expose] public section

/-! Actual separation differences for the Lloyd, shell, and overlap arrays.
These are the input identities for critical-length separation propagation. -/
namespace QuantumFormalizations.HammingBound

def krawtchoukAt (k n s : ℕ) (a : ℤ) : ℤ :=
  lloydAt k n s a - lloydAt k n s (a-1)

private theorem true_mask (n s : ℕ) :
    true :: distanceMask n s = distanceMask (n+1) (s+1) := by
  simp [distanceMask, List.replicate_succ, Nat.add_sub_add_right]

theorem lloydAt_shift (k n s : ℕ) (a : ℤ) :
    lloydAt k (n+1) (s+1) a = krawtchoukAt k n s a := by
  unfold lloydAt krawtchoukAt
  rw [← true_mask]
  simp [lloydAt, lloyd, nonzeroWeight, sub_eq_add_neg]

theorem lloydAt_separation_diff (k n s : ℕ) (h : s ≤ n) (a : ℤ) :
    lloydAt k (n+1) (s+1) a - lloydAt k (n+1) s a =
      -((k:ℤ)+2)*lloydAt k n s (a-1) := by
  rw [lloydAt_shift, lloydAt_succ_length k n s h]
  unfold krawtchoukAt
  ring

/-- The first-difference identity (S98), for the exact coefficient array. -/
theorem krawtchoukAt_separation_diff (k n s : ℕ) (h : s ≤ n) (a : ℤ) :
    krawtchoukAt k (n+1) (s+1) a - krawtchoukAt k (n+1) s a =
      -((k:ℤ)+2)*krawtchoukAt k n s (a-1) := by
  unfold krawtchoukAt
  calc
    _ = (lloydAt k (n+1) (s+1) a - lloydAt k (n+1) s a) -
        (lloydAt k (n+1) (s+1) (a-1) - lloydAt k (n+1) s (a-1)) := by ring
    _ = _ := by rw [lloydAt_separation_diff k n s h, lloydAt_separation_diff k n s h]; ring

/-- The overlap decrement is exactly the balanced coefficient (S59). -/
theorem overlapAt_separation_diff (k n s : ℕ) (a b : ℤ) (h : s < n) :
    overlapAt k n s a b - overlapAt k n (s+1) a b = balancedCoefficient k n s a b :=
  intersection_sub_succ k n s a b h

#print axioms QuantumFormalizations.HammingBound.krawtchoukAt_separation_diff
#print axioms QuantumFormalizations.HammingBound.overlapAt_separation_diff
end QuantumFormalizations.HammingBound
