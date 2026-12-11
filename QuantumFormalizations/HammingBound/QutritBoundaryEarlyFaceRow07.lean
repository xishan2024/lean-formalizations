module

import QuantumFormalizations.HammingBound.QutritBoundaryEarlyFaceRow06
public import QuantumFormalizations.HammingBound.QutritBoundaryIntegerData

@[expose] public section
namespace HammingKernelLite
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem boundaryEarlyFaceRow07 :
    bivariateIntegerRowCheck 13 13 boundaryCoeffEarlyFace 7 = true := by decide +kernel

#print axioms boundaryEarlyFaceRow07
end HammingKernelLite
