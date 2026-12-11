module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox01.CheckI0J2
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox01.TableI0
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox01MemoCheckI0J3 :
    checkAffineSlab3Skip (dropFin4 earlyBox01D) (dropFin4 earlyBox01L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox01MemoI0) 3 = true := by
  decide +kernel

#print axioms earlyBox01MemoCheckI0J3
end HammingKernelLite
