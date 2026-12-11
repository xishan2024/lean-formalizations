module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox09.CheckI0J9
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox01.TableI0
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox09MemoCheckI0J10 :
    checkAffineSlab3Skip (dropFin4 earlyBox09D) (dropFin4 earlyBox09L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox01MemoI0) 10 = true := by
  decide +kernel

#print axioms earlyBox09MemoCheckI0J10
end HammingKernelLite
