module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox18.CheckI7J10
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox05.TableI7
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox18MemoCheckI7J11 :
    checkAffineSlab3Skip (dropFin4 earlyBox18D) (dropFin4 earlyBox18L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox05MemoI7) 11 = true := by
  decide +kernel

#print axioms earlyBox18MemoCheckI7J11
end HammingKernelLite
