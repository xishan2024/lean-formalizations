import QuantumFormalizations.HammingBound.QutritCachedAffineWeights
import QuantumFormalizations.HammingBound.QutritEarlyMultiplierBoxesData

namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix
set_option maxHeartbeats 0
set_option maxRecDepth 16000
theorem multEarlyInteriorGroup12 :
    ((multEarlyInteriorBoxes.drop 12).take 3).all multEarlyInteriorTest=true := by
  have h : ((multEarlyInteriorBoxes.drop 12).take 3).all (fun b =>
      fastCheckSharedWeights4 b.1 b.2 (fun _ => 1) multEarlyInteriorDegree multEarlyInteriorCoeff) = true := by
    native_decide
  simpa only [multEarlyInteriorTest, fastCheckSharedWeights4_eq] using h

#print axioms multEarlyInteriorGroup12

end QuantumFormalizations.HammingBound
