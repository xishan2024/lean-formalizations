module

import QuantumFormalizations.HammingBound.QutritBoundarySOneRow03
public import QuantumFormalizations.HammingBound.QutritBoundaryIntegerData

@[expose] public section
namespace HammingKernelLite
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem boundarySOneRow04 :
    bivariateIntegerRowCheck 11 5 boundaryCoeffSOne 4 = true := by decide +kernel

#print axioms boundarySOneRow04
end HammingKernelLite
