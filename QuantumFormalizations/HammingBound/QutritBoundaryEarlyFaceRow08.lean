module

import QuantumFormalizations.HammingBound.QutritBoundaryEarlyFaceRow07
public import QuantumFormalizations.HammingBound.QutritBoundaryIntegerData

@[expose] public section
namespace HammingKernelLite
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem boundaryEarlyFaceRow08 :
    bivariateIntegerRowCheck 13 13 boundaryCoeffEarlyFace 8 = true := by decide +kernel

#print axioms boundaryEarlyFaceRow08
end HammingKernelLite
