module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox24.CheckI5J9
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox01.TableI5
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox24MemoCheckI5J10 :
    checkAffineSlab3Skip (dropFin4 earlyBox24D) (dropFin4 earlyBox24L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox01MemoI5) 10 = true := by
  decide +kernel

#print axioms earlyBox24MemoCheckI5J10
end HammingKernelLite
