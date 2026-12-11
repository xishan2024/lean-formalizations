module

import QuantumFormalizations.HammingBound.QutritBoundaryEarlyFaceRow03
public import QuantumFormalizations.HammingBound.QutritBoundaryIntegerData

@[expose] public section
namespace HammingKernelLite
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem boundaryEarlyFaceRow04 :
    bivariateIntegerRowCheck 13 13 boundaryCoeffEarlyFace 4 = true := by decide +kernel

#print axioms boundaryEarlyFaceRow04
end HammingKernelLite
