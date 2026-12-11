module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox32.CheckI6J9
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox29.TableI6
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox32MemoCheckI6J10 :
    checkAffineSlab3Skip (dropFin4 earlyBox32D) (dropFin4 earlyBox32L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox29MemoI6) 10 = true := by
  decide +kernel

#print axioms earlyBox32MemoCheckI6J10
end HammingKernelLite
