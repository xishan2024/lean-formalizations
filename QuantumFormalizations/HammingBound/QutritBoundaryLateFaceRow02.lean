module

import QuantumFormalizations.HammingBound.QutritBoundaryLateFaceRow01
public import QuantumFormalizations.HammingBound.QutritBoundaryIntegerData

@[expose] public section
namespace HammingKernelLite
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem boundaryLateFaceRow02 :
    bivariateIntegerRowCheck 9 13 boundaryCoeffLateFace 2 = true := by decide +kernel

#print axioms boundaryLateFaceRow02
end HammingKernelLite
