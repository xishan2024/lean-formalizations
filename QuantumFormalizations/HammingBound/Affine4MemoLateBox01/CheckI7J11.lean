module

import QuantumFormalizations.HammingBound.Affine4MemoLateBox01.CheckI7J10
public import QuantumFormalizations.HammingBound.Affine4MemoLateBox00.TableI7
public import QuantumFormalizations.HammingBound.AffineKernelLiteLateGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem lateBox01MemoCheckI7J11 :
    checkAffineSlab3Skip (dropFin4 lateBox01D) (dropFin4 lateBox01L) (fun _ => 1)
      (dropFin4 affineLateDegree) (affineMemoRead lateBox00MemoI7) 11 = true := by
  decide +kernel

#print axioms lateBox01MemoCheckI7J11
end HammingKernelLite
