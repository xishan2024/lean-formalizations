module

import QuantumFormalizations.HammingBound.QutritBoundarySOneRow05
public import QuantumFormalizations.HammingBound.QutritBoundaryIntegerData

@[expose] public section
namespace HammingKernelLite
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem boundarySOneRow06 :
    bivariateIntegerRowCheck 11 5 boundaryCoeffSOne 6 = true := by decide +kernel

#print axioms boundarySOneRow06
end HammingKernelLite
