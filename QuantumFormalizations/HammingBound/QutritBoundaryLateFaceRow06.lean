module

import QuantumFormalizations.HammingBound.QutritBoundaryLateFaceRow05
public import QuantumFormalizations.HammingBound.QutritBoundaryIntegerData

@[expose] public section
namespace HammingKernelLite
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem boundaryLateFaceRow06 :
    bivariateIntegerRowCheck 9 13 boundaryCoeffLateFace 6 = true := by decide +kernel

#print axioms boundaryLateFaceRow06
end HammingKernelLite
