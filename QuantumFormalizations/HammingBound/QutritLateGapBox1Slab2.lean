module

import QuantumFormalizations.HammingBound.QutritLateGapBox1Slab1
public import QuantumFormalizations.HammingBound.AffineKernelLiteLateGapData

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem gapLateKernel_box1_slab2 :
    checkAffineSlab3Skip gapLateBoxD1 gapLateBoxL1 (fun _ => 1)
      gapLateDegree gapLateCoeff 2 = true := by
  decide +kernel

#print axioms gapLateKernel_box1_slab2
end HammingKernelLite
