module

import QuantumFormalizations.HammingBound.QutritBoundaryLateFaceRow03
public import QuantumFormalizations.HammingBound.QutritBoundaryIntegerData

@[expose] public section
namespace HammingKernelLite
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem boundaryLateFaceRow04 :
    bivariateIntegerRowCheck 9 13 boundaryCoeffLateFace 4 = true := by decide +kernel

#print axioms boundaryLateFaceRow04
end HammingKernelLite
