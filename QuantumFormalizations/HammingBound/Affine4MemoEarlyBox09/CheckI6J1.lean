module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox09.CheckI6J0
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox01.TableI6
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox09MemoCheckI6J1 :
    checkAffineSlab3Skip (dropFin4 earlyBox09D) (dropFin4 earlyBox09L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox01MemoI6) 1 = true := by
  decide +kernel

#print axioms earlyBox09MemoCheckI6J1
end HammingKernelLite
