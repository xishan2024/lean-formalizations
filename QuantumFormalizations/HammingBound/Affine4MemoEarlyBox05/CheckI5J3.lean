module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox05.CheckI5J2
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox05.TableI5
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox05MemoCheckI5J3 :
    checkAffineSlab3Skip (dropFin4 earlyBox05D) (dropFin4 earlyBox05L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox05MemoI5) 3 = true := by
  decide +kernel

#print axioms earlyBox05MemoCheckI5J3
end HammingKernelLite
