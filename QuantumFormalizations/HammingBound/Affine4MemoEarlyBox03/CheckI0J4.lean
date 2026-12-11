module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox03.CheckI0J3
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox01.TableI0
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox03MemoCheckI0J4 :
    checkAffineSlab3Skip (dropFin4 earlyBox03D) (dropFin4 earlyBox03L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox01MemoI0) 4 = true := by
  decide +kernel

#print axioms earlyBox03MemoCheckI0J4
end HammingKernelLite
