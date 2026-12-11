module

public import QuantumFormalizations.HammingBound.QutritSparseEarlyInteriorData

@[expose] public section

namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def multEarlyInteriorBoxes := multEarlyInteriorTree.leafBoxes (fun _ => 1) (fun _ => 0)
def multEarlyInteriorTest (b : (Fin 4 → ℕ) × (Fin 4 → ℕ)) : Bool :=
  fastCheckAffine4 b.1 b.2 (fun _ => 1) multEarlyInteriorDegree multEarlyInteriorCoeff

end QuantumFormalizations.HammingBound
