module

import QuantumFormalizations.HammingBound.QutritBoundaryLateFaceRow00
public import QuantumFormalizations.HammingBound.QutritBoundaryIntegerData

@[expose] public section
namespace HammingKernelLite
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem boundaryLateFaceRow01 :
    bivariateIntegerRowCheck 9 13 boundaryCoeffLateFace 1 = true := by decide +kernel

#print axioms boundaryLateFaceRow01
end HammingKernelLite
