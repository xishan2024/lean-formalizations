import QuantumFormalizations.HammingBound.QutritCachedAffineWeights
import QuantumFormalizations.HammingBound.QutritSparseLateInteriorSound

namespace QuantumFormalizations.HammingBound
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem multLateInteriorControlOK_verified : multLateInteriorControlOK := by
  have h : ((multLateInteriorTree.leafBoxes (fun _ => 1) (fun _ => 0)).all
      (fun b => fastCheckSharedWeights4 b.1 b.2 (fun _ => 1) multLateInteriorDegree multLateInteriorCoeff)) = true := by
    native_decide
  simpa only [multLateInteriorControlOK, fastCheckSharedWeights4_eq] using h

#print axioms multLateInteriorControlOK_verified
end QuantumFormalizations.HammingBound
