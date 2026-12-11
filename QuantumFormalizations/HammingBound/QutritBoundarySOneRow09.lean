module

import QuantumFormalizations.HammingBound.QutritBoundarySOneRow08
public import QuantumFormalizations.HammingBound.QutritBoundaryIntegerData

@[expose] public section
namespace HammingKernelLite
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem boundarySOneRow09 :
    bivariateIntegerRowCheck 11 5 boundaryCoeffSOne 9 = true := by decide +kernel

#print axioms boundarySOneRow09
end HammingKernelLite
