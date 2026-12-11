module

import QuantumFormalizations.HammingBound.QutritLateGapBox2Slab5
public import QuantumFormalizations.HammingBound.AffineKernelLiteLateGapData

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem gapLateKernel_box2_slab6 :
    checkAffineSlab3Skip gapLateBoxD2 gapLateBoxL2 (fun _ => 1)
      gapLateDegree gapLateCoeff 6 = true := by
  decide +kernel

#print axioms gapLateKernel_box2_slab6
end HammingKernelLite
