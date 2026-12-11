module

import QuantumFormalizations.HammingBound.QutritBoundaryLateFaceRow08
public import QuantumFormalizations.HammingBound.QutritBoundaryIntegerData

@[expose] public section
namespace HammingKernelLite
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem boundaryLateFaceRow09 :
    bivariateIntegerRowCheck 9 13 boundaryCoeffLateFace 9 = true := by decide +kernel

#print axioms boundaryLateFaceRow09
end HammingKernelLite
