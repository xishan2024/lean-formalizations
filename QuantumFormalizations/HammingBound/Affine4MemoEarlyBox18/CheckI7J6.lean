module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox18.CheckI7J5
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox05.TableI7
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox18MemoCheckI7J6 :
    checkAffineSlab3Skip (dropFin4 earlyBox18D) (dropFin4 earlyBox18L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox05MemoI7) 6 = true := by
  decide +kernel

#print axioms earlyBox18MemoCheckI7J6
end HammingKernelLite
