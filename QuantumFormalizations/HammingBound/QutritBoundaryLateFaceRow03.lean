module

import QuantumFormalizations.HammingBound.QutritBoundaryLateFaceRow02
public import QuantumFormalizations.HammingBound.QutritBoundaryIntegerData

@[expose] public section
namespace HammingKernelLite
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem boundaryLateFaceRow03 :
    bivariateIntegerRowCheck 9 13 boundaryCoeffLateFace 3 = true := by decide +kernel

#print axioms boundaryLateFaceRow03
end HammingKernelLite
