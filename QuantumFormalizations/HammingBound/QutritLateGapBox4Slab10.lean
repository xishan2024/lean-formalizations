module

import QuantumFormalizations.HammingBound.QutritLateGapBox4Slab9
public import QuantumFormalizations.HammingBound.AffineKernelLiteLateGapData

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem gapLateKernel_box4_slab10 :
    checkAffineSlab3Skip gapLateBoxD4 gapLateBoxL4 (fun _ => 1)
      gapLateDegree gapLateCoeff 10 = true := by
  decide +kernel

#print axioms gapLateKernel_box4_slab10
end HammingKernelLite
