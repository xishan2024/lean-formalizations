module

import QuantumFormalizations.HammingBound.QutritBoundarySOneRow01
public import QuantumFormalizations.HammingBound.QutritBoundaryIntegerData

@[expose] public section
namespace HammingKernelLite
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem boundarySOneRow02 :
    bivariateIntegerRowCheck 11 5 boundaryCoeffSOne 2 = true := by decide +kernel

#print axioms boundarySOneRow02
end HammingKernelLite
