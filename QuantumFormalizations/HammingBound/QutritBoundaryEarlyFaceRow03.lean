module

import QuantumFormalizations.HammingBound.QutritBoundaryEarlyFaceRow02
public import QuantumFormalizations.HammingBound.QutritBoundaryIntegerData

@[expose] public section
namespace HammingKernelLite
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem boundaryEarlyFaceRow03 :
    bivariateIntegerRowCheck 13 13 boundaryCoeffEarlyFace 3 = true := by decide +kernel

#print axioms boundaryEarlyFaceRow03
end HammingKernelLite
