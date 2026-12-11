module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox05.CheckI0J3
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox05.TableI0
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox05MemoCheckI0J4 :
    checkAffineSlab3Skip (dropFin4 earlyBox05D) (dropFin4 earlyBox05L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox05MemoI0) 4 = true := by
  decide +kernel

#print axioms earlyBox05MemoCheckI0J4
end HammingKernelLite
