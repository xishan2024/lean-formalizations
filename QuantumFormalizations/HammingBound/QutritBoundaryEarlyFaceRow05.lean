module

import QuantumFormalizations.HammingBound.QutritBoundaryEarlyFaceRow04
public import QuantumFormalizations.HammingBound.QutritBoundaryIntegerData

@[expose] public section
namespace HammingKernelLite
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem boundaryEarlyFaceRow05 :
    bivariateIntegerRowCheck 13 13 boundaryCoeffEarlyFace 5 = true := by decide +kernel

#print axioms boundaryEarlyFaceRow05
end HammingKernelLite
