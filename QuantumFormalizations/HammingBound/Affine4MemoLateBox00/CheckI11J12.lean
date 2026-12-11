module

import QuantumFormalizations.HammingBound.Affine4MemoLateBox00.CheckI11J11
public import QuantumFormalizations.HammingBound.Affine4MemoLateBox00.TableI11
public import QuantumFormalizations.HammingBound.AffineKernelLiteLateGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem lateBox00MemoCheckI11J12 :
    checkAffineSlab3Skip (dropFin4 lateBox00D) (dropFin4 lateBox00L) (fun _ => 1)
      (dropFin4 affineLateDegree) (affineMemoRead lateBox00MemoI11) 12 = true := by
  decide +kernel

#print axioms lateBox00MemoCheckI11J12
end HammingKernelLite
