module

import QuantumFormalizations.HammingBound.QutritBoundaryEarlyFaceRow10
public import QuantumFormalizations.HammingBound.QutritBoundaryIntegerData

@[expose] public section
namespace HammingKernelLite
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem boundaryEarlyFaceRow11 :
    bivariateIntegerRowCheck 13 13 boundaryCoeffEarlyFace 11 = true := by decide +kernel

#print axioms boundaryEarlyFaceRow11
end HammingKernelLite
