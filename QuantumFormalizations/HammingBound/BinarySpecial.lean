module

public import QuantumFormalizations.HammingBound.BinaryCritical
public import QuantumFormalizations.HammingBound.JacobiSupport

@[expose] public section

namespace QuantumFormalizations.HammingBound

open scoped BigOperators

/-- The only nonterminal short exceptional shell left by the symbolic
support-five bound. Its two finite quantities are 4890 and 3220. -/
theorem binary_nodeEdge_four_five : BinaryNodeEdge 4 5 := by
  have hv : alignedVolume 2 18 1=55 := by
    change alignedVolume 2 18 ((1:ℕ):ℤ)=55
    rw [alignedVolume_eq_binomialVolume]
    norm_num [binomialVolume,binomialWeight,Finset.sum_range_succ]
  have hC : (overlapAt 2 (17+5+1) 5 4 4:ℝ)=4890 := by
    change (overlapAt 2 (17+5+1) 5 ((4:ℕ):ℤ) ((4:ℕ):ℤ):ℝ)=4890
    rw [overlapAt_localContribution]
    norm_num [Finset.sum_range_succ,localContribution,localOverlapInner,hv,alignedVolume_zero,
      alignedVolume_neg 2 18 (-1) (by decide),show Nat.choose 4 2=6 by decide,
      show Nat.choose 5 2=10 by decide,show Nat.choose 5 3=10 by decide]
  have hI : balancedCoefficient 2 (17+5+1) 5 4 4=3220 := by
    change balancedCoefficient 2 (17+5+1) 5 ((4:ℕ):ℤ) ((4:ℕ):ℤ)=3220
    rw [balancedCoefficient_nodes_support]
    norm_num [Finset.sum_range_succ,balancedNode,binomialWeight,
      show Nat.choose 4 2=6 by decide,show Nat.choose 5 3=10 by decide]
  have hCi : overlapAt 2 (17+5+1) 5 4 4=4890 := by exact_mod_cast hC
  unfold BinaryNodeEdge
  dsimp only
  change (4*(4:ℤ))*(2*(18*(4:ℤ)-5*5-1)-4*4)*overlapAt 2 (17+5+1) 5 4 4 ≤
    (18*(4:ℤ)-5*5-1)^2*balancedCoefficient 2 (17+5+1) 5 4 4
  rw [hCi,hI]
  norm_num

#print axioms binary_nodeEdge_four_five
end QuantumFormalizations.HammingBound
