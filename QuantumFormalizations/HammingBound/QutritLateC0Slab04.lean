module

import QuantumFormalizations.HammingBound.QutritLateC0Slab03
public import QuantumFormalizations.HammingBound.AffineKernelLiteLateC0Data

@[expose] public section
namespace HammingKernelLite
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem c0SlabLate4 :
    checkAffineSlab3Skip (fun _ => 1) (fun _ => 0) (fun _ => 1)
      multLateC0Degree multLateC0Coeff 4 = true := by decide +kernel

#print axioms c0SlabLate4
end HammingKernelLite
