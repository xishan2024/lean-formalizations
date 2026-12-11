module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox18.CheckI3J9
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox05.TableI3
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox18MemoCheckI3J10 :
    checkAffineSlab3Skip (dropFin4 earlyBox18D) (dropFin4 earlyBox18L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox05MemoI3) 10 = true := by
  decide +kernel

#print axioms earlyBox18MemoCheckI3J10
end HammingKernelLite
