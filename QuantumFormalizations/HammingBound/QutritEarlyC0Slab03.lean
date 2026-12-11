module

import QuantumFormalizations.HammingBound.QutritEarlyC0Slab02
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyC0Data

@[expose] public section
namespace HammingKernelLite
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem c0SlabEarly3 :
    checkAffineSlab3Skip (fun _ => 1) (fun _ => 0) (fun _ => 1)
      multEarlyC0Degree multEarlyC0Coeff 3 = true := by decide +kernel

#print axioms c0SlabEarly3
end HammingKernelLite
