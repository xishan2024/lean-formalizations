module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox24.CheckI3J2
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox01.TableI3
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox24MemoCheckI3J3 :
    checkAffineSlab3Skip (dropFin4 earlyBox24D) (dropFin4 earlyBox24L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox01MemoI3) 3 = true := by
  decide +kernel

#print axioms earlyBox24MemoCheckI3J3
end HammingKernelLite
