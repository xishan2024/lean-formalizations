module

import QuantumFormalizations.HammingBound.QutritLateGapBox1Slab10
public import QuantumFormalizations.HammingBound.AffineKernelLiteLateGapData

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem gapLateKernel_box2_slab0 :
    checkAffineSlab3Skip gapLateBoxD2 gapLateBoxL2 (fun _ => 1)
      gapLateDegree gapLateCoeff 0 = true := by
  decide +kernel

#print axioms gapLateKernel_box2_slab0
end HammingKernelLite
