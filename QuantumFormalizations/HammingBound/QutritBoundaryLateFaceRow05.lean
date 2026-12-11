module

import QuantumFormalizations.HammingBound.QutritBoundaryLateFaceRow04
public import QuantumFormalizations.HammingBound.QutritBoundaryIntegerData

@[expose] public section
namespace HammingKernelLite
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem boundaryLateFaceRow05 :
    bivariateIntegerRowCheck 9 13 boundaryCoeffLateFace 5 = true := by decide +kernel

#print axioms boundaryLateFaceRow05
end HammingKernelLite
