module

import QuantumFormalizations.HammingBound.QutritBoundaryLateFaceRow07
public import QuantumFormalizations.HammingBound.QutritBoundaryIntegerData

@[expose] public section
namespace HammingKernelLite
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem boundaryLateFaceRow08 :
    bivariateIntegerRowCheck 9 13 boundaryCoeffLateFace 8 = true := by decide +kernel

#print axioms boundaryLateFaceRow08
end HammingKernelLite
