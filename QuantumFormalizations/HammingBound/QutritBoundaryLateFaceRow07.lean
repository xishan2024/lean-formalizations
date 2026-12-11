module

import QuantumFormalizations.HammingBound.QutritBoundaryLateFaceRow06
public import QuantumFormalizations.HammingBound.QutritBoundaryIntegerData

@[expose] public section
namespace HammingKernelLite
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem boundaryLateFaceRow07 :
    bivariateIntegerRowCheck 9 13 boundaryCoeffLateFace 7 = true := by decide +kernel

#print axioms boundaryLateFaceRow07
end HammingKernelLite
