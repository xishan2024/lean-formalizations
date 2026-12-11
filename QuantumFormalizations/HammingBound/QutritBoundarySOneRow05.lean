module

import QuantumFormalizations.HammingBound.QutritBoundarySOneRow04
public import QuantumFormalizations.HammingBound.QutritBoundaryIntegerData

@[expose] public section
namespace HammingKernelLite
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem boundarySOneRow05 :
    bivariateIntegerRowCheck 11 5 boundaryCoeffSOne 5 = true := by decide +kernel

#print axioms boundarySOneRow05
end HammingKernelLite
