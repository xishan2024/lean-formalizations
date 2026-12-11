module

import QuantumFormalizations.HammingBound.Affine4MemoLateBox00.CheckI7J7
public import QuantumFormalizations.HammingBound.Affine4MemoLateBox00.TableI7
public import QuantumFormalizations.HammingBound.AffineKernelLiteLateGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem lateBox00MemoCheckI7J8 :
    checkAffineSlab3Skip (dropFin4 lateBox00D) (dropFin4 lateBox00L) (fun _ => 1)
      (dropFin4 affineLateDegree) (affineMemoRead lateBox00MemoI7) 8 = true := by
  decide +kernel

#print axioms lateBox00MemoCheckI7J8
end HammingKernelLite
