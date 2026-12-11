module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox14.CheckI6J3
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox01.TableI6
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox14MemoCheckI6J4 :
    checkAffineSlab3Skip (dropFin4 earlyBox14D) (dropFin4 earlyBox14L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox01MemoI6) 4 = true := by
  decide +kernel

#print axioms earlyBox14MemoCheckI6J4
end HammingKernelLite
