module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox03.CheckI7J3
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox01.TableI7
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox03MemoCheckI7J4 :
    checkAffineSlab3Skip (dropFin4 earlyBox03D) (dropFin4 earlyBox03L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox01MemoI7) 4 = true := by
  decide +kernel

#print axioms earlyBox03MemoCheckI7J4
end HammingKernelLite
