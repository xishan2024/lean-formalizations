module

import QuantumFormalizations.HammingBound.QutritBoundaryEarlyFaceRow09
public import QuantumFormalizations.HammingBound.QutritBoundaryIntegerData

@[expose] public section
namespace HammingKernelLite
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem boundaryEarlyFaceRow10 :
    bivariateIntegerRowCheck 13 13 boundaryCoeffEarlyFace 10 = true := by decide +kernel

#print axioms boundaryEarlyFaceRow10
end HammingKernelLite
