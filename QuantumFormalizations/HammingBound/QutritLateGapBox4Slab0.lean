module

import QuantumFormalizations.HammingBound.QutritLateGapBox3Slab10
public import QuantumFormalizations.HammingBound.AffineKernelLiteLateGapData

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem gapLateKernel_box4_slab0 :
    checkAffineSlab3Skip gapLateBoxD4 gapLateBoxL4 (fun _ => 1)
      gapLateDegree gapLateCoeff 0 = true := by
  decide +kernel

#print axioms gapLateKernel_box4_slab0
end HammingKernelLite
