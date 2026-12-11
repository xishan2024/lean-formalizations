module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox15.CheckI5J0
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox01.TableI5
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox15MemoCheckI5J1 :
    checkAffineSlab3Skip (dropFin4 earlyBox15D) (dropFin4 earlyBox15L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox01MemoI5) 1 = true := by
  decide +kernel

#print axioms earlyBox15MemoCheckI5J1
end HammingKernelLite
