module

import QuantumFormalizations.HammingBound.QutritLateGapBox0Slab8
public import QuantumFormalizations.HammingBound.AffineKernelLiteLateGapData

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem gapLateKernel_box0_slab9 :
    checkAffineSlab3Skip gapLateBoxD0 gapLateBoxL0 (fun _ => 1)
      gapLateDegree gapLateCoeff 9 = true := by
  decide +kernel

#print axioms gapLateKernel_box0_slab9
end HammingKernelLite
