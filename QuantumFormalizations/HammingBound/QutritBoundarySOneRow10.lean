module

import QuantumFormalizations.HammingBound.QutritBoundarySOneRow09
public import QuantumFormalizations.HammingBound.QutritBoundaryIntegerData

@[expose] public section
namespace HammingKernelLite
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem boundarySOneRow10 :
    bivariateIntegerRowCheck 11 5 boundaryCoeffSOne 10 = true := by decide +kernel

#print axioms boundarySOneRow10
end HammingKernelLite
