module

import QuantumFormalizations.HammingBound.QutritBoundarySOneRow06
public import QuantumFormalizations.HammingBound.QutritBoundaryIntegerData

@[expose] public section
namespace HammingKernelLite
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem boundarySOneRow07 :
    bivariateIntegerRowCheck 11 5 boundaryCoeffSOne 7 = true := by decide +kernel

#print axioms boundarySOneRow07
end HammingKernelLite
