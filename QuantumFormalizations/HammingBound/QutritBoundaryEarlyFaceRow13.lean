module

import QuantumFormalizations.HammingBound.QutritBoundaryEarlyFaceRow12
public import QuantumFormalizations.HammingBound.QutritBoundaryIntegerData

@[expose] public section
namespace HammingKernelLite
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem boundaryEarlyFaceRow13 :
    bivariateIntegerRowCheck 13 13 boundaryCoeffEarlyFace 13 = true := by decide +kernel

#print axioms boundaryEarlyFaceRow13
end HammingKernelLite
