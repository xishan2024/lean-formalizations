module

import QuantumFormalizations.HammingBound.QutritBoundaryEarlyFaceRow08
public import QuantumFormalizations.HammingBound.QutritBoundaryIntegerData

@[expose] public section
namespace HammingKernelLite
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem boundaryEarlyFaceRow09 :
    bivariateIntegerRowCheck 13 13 boundaryCoeffEarlyFace 9 = true := by decide +kernel

#print axioms boundaryEarlyFaceRow09
end HammingKernelLite
