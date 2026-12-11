module

import QuantumFormalizations.HammingBound.QutritBoundaryEarlyFaceRow11
public import QuantumFormalizations.HammingBound.QutritBoundaryIntegerData

@[expose] public section
namespace HammingKernelLite
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem boundaryEarlyFaceRow12 :
    bivariateIntegerRowCheck 13 13 boundaryCoeffEarlyFace 12 = true := by decide +kernel

#print axioms boundaryEarlyFaceRow12
end HammingKernelLite
