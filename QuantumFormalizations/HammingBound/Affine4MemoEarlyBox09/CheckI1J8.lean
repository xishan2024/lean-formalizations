module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox09.CheckI1J7
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox01.TableI1
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox09MemoCheckI1J8 :
    checkAffineSlab3Skip (dropFin4 earlyBox09D) (dropFin4 earlyBox09L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox01MemoI1) 8 = true := by
  decide +kernel

#print axioms earlyBox09MemoCheckI1J8
end HammingKernelLite
