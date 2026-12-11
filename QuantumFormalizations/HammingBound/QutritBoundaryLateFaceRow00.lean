module

public import QuantumFormalizations.HammingBound.QutritBoundaryIntegerData

@[expose] public section
namespace HammingKernelLite
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem boundaryLateFaceRow00 :
    bivariateIntegerRowCheck 9 13 boundaryCoeffLateFace 0 = true := by decide +kernel

#print axioms boundaryLateFaceRow00
end HammingKernelLite
