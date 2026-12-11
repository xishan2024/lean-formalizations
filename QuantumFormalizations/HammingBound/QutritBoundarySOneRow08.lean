module

import QuantumFormalizations.HammingBound.QutritBoundarySOneRow07
public import QuantumFormalizations.HammingBound.QutritBoundaryIntegerData

@[expose] public section
namespace HammingKernelLite
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem boundarySOneRow08 :
    bivariateIntegerRowCheck 11 5 boundaryCoeffSOne 8 = true := by decide +kernel

#print axioms boundarySOneRow08
end HammingKernelLite
