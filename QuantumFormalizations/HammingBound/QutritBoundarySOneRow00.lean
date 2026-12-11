module

public import QuantumFormalizations.HammingBound.QutritBoundaryIntegerData

@[expose] public section
namespace HammingKernelLite
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem boundarySOneRow00 :
    bivariateIntegerRowCheck 11 5 boundaryCoeffSOne 0 = true := by decide +kernel

#print axioms boundarySOneRow00
end HammingKernelLite
