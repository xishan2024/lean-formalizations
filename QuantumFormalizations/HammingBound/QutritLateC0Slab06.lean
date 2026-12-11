module

import QuantumFormalizations.HammingBound.QutritLateC0Slab05
public import QuantumFormalizations.HammingBound.AffineKernelLiteLateC0Data

@[expose] public section
namespace HammingKernelLite
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem c0SlabLate6 :
    checkAffineSlab3Skip (fun _ => 1) (fun _ => 0) (fun _ => 1)
      multLateC0Degree multLateC0Coeff 6 = true := by decide +kernel

#print axioms c0SlabLate6
end HammingKernelLite
