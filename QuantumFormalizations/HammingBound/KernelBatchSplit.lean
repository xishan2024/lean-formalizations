module

public import QuantumFormalizations.HammingBound.QutritBalancedRatio

@[expose] public section

namespace QuantumFormalizations.HammingBound

/-- Adjacent independently checked radius blocks assemble to exactly their union. -/
theorem sharedBalancedCheckBlock_join (start m n : ℕ)
    (left : sharedBalancedCheckBlock start m = true)
    (right : sharedBalancedCheckBlock (start+m) n = true) :
    sharedBalancedCheckBlock start (m+n) = true :=
  HammingKernelChunks.checkInterval_of_split optimizedBalancedCheckRadius start m n left right

#print axioms sharedBalancedCheckBlock_join
end QuantumFormalizations.HammingBound
