module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox32.CheckI6J3
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox29.TableI6
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox32MemoCheckI6J4 :
    checkAffineSlab3Skip (dropFin4 earlyBox32D) (dropFin4 earlyBox32L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox29MemoI6) 4 = true := by
  decide +kernel

#print axioms earlyBox32MemoCheckI6J4
end HammingKernelLite
