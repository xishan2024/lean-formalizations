import QuantumFormalizations.HammingBound.BinaryTerminal

namespace QuantumFormalizations.HammingBound

open scoped BigOperators

private theorem binary_min_shift (t c p q : ℤ) :
    min (t-c-p) (t-c-q) = t-(c+max p q) := by
  by_cases h : p≤q
  · rw [max_eq_right h,min_eq_right (by omega)]
    omega
  · rw [max_eq_left (by omega),min_eq_left (by omega)]
    omega

theorem binary_low_overlap_exact_two (N t : ℕ) (ht : 2≤t) :
    (overlapAt 2 (N+2+1) 2 (t:ℤ) (t:ℤ):ℝ) =
      2*(alignedVolume 2 (N+1) ((t:ℤ)-1):ℝ) +
      14*(alignedVolume 2 (N+1) ((t:ℤ)-2):ℝ) := by
  rw [overlapAt_localContribution, min_eq_left (by omega)]
  norm_num [Finset.sum_range_succ,localContribution,localOverlapInner,binary_min_shift, show Nat.choose 4 2=6 by decide, show Nat.choose 5 2=10 by decide, show Nat.choose 5 3=10 by decide] <;> ring

theorem binary_low_overlap_exact_three (N t : ℕ) (ht : 3≤t) :
    (overlapAt 2 (N+3+1) 3 (t:ℤ) (t:ℤ):ℝ) =
      18*(alignedVolume 2 (N+1) ((t:ℤ)-2):ℝ) +
      46*(alignedVolume 2 (N+1) ((t:ℤ)-3):ℝ) := by
  rw [overlapAt_localContribution, min_eq_left (by omega)]
  norm_num [Finset.sum_range_succ,localContribution,localOverlapInner,binary_min_shift, show Nat.choose 4 2=6 by decide, show Nat.choose 5 2=10 by decide, show Nat.choose 5 3=10 by decide] <;> ring

theorem binary_low_overlap_exact_five (N t : ℕ) (ht : 5≤t) :
    (overlapAt 2 (N+5+1) 5 (t:ℤ) (t:ℤ):ℝ) =
      80*(alignedVolume 2 (N+1) ((t:ℤ)-3):ℝ) +
      490*(alignedVolume 2 (N+1) ((t:ℤ)-4):ℝ) +
      454*(alignedVolume 2 (N+1) ((t:ℤ)-5):ℝ) := by
  rw [overlapAt_localContribution, min_eq_left (by omega)]
  norm_num [Finset.sum_range_succ,localContribution,localOverlapInner,binary_min_shift, show Nat.choose 4 2=6 by decide, show Nat.choose 5 2=10 by decide, show Nat.choose 5 3=10 by decide] <;> ring

theorem binary_low_increment_exact_two (N t : ℕ) (ht : 2≤t) :
    balancedCoefficient 2 (N+2+1) 2 (t:ℤ) (t:ℤ) =
      2*(binomialWeight 3 N (t-1):ℤ)+4*(binomialWeight 3 N (t-2):ℤ) := by
  rw [balancedCoefficient_nodes_support,min_eq_left (by omega)]
  norm_num [Finset.sum_range_succ,balancedNode, show 1≤t by omega, ht]
  simp only [show N+2+1-2-1=N by omega, show 3+N-2-1=N by omega]

theorem binary_low_increment_exact_three (N t : ℕ) (ht : 3≤t) :
    balancedCoefficient 2 (N+3+1) 3 (t:ℤ) (t:ℤ) =
      12*(binomialWeight 3 N (t-2):ℤ)+8*(binomialWeight 3 N (t-3):ℤ) := by
  rw [balancedCoefficient_nodes_support,min_eq_left (by omega)]
  norm_num [Finset.sum_range_succ,balancedNode, show 2≤t by omega, ht]
  simp only [show N+3+1-3-1=N by omega, show 4+N-3-1=N by omega, show t-1-1=t-2 by omega]

theorem binary_low_increment_exact_five (N t : ℕ) (ht : 5≤t) :
    balancedCoefficient 2 (N+5+1) 5 (t:ℤ) (t:ℤ) =
      60*(binomialWeight 3 N (t-3):ℤ)+160*(binomialWeight 3 N (t-4):ℤ)+
      32*(binomialWeight 3 N (t-5):ℤ) := by
  rw [balancedCoefficient_nodes_support,min_eq_left (by omega)]
  norm_num [Finset.sum_range_succ,balancedNode,show 3≤t by omega, show 4≤t by omega, ht, show Nat.choose 4 2=6 by decide, show Nat.choose 5 3=10 by decide]
  simp only [show N+5+1-5-1=N by omega, show 6+N-5-1=N by omega, show t-1-2=t-3 by omega, show t-3-1=t-4 by omega]
  <;> ring

#print axioms binary_low_overlap_exact_five
#print axioms binary_low_increment_exact_five
end QuantumFormalizations.HammingBound
