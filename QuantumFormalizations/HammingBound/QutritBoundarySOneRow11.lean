module

import QuantumFormalizations.HammingBound.QutritBoundarySOneRow10
public import QuantumFormalizations.HammingBound.QutritBoundaryIntegerData

@[expose] public section
namespace HammingKernelLite
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem boundarySOneRow11 :
    bivariateIntegerRowCheck 11 5 boundaryCoeffSOne 11 = true := by decide +kernel

#print axioms boundarySOneRow11
end HammingKernelLite
