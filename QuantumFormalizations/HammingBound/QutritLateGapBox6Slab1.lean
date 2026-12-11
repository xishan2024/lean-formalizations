module

import QuantumFormalizations.HammingBound.QutritLateGapBox6Slab0
public import QuantumFormalizations.HammingBound.AffineKernelLiteLateGapData

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem gapLateKernel_box6_slab1 :
    checkAffineSlab3Skip gapLateBoxD6 gapLateBoxL6 (fun _ => 1)
      gapLateDegree gapLateCoeff 1 = true := by
  decide +kernel

#print axioms gapLateKernel_box6_slab1
end HammingKernelLite
