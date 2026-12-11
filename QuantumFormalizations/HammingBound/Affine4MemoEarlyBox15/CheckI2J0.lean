module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox15.CheckI1J11
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox01.TableI2
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox15MemoCheckI2J0 :
    checkAffineSlab3Skip (dropFin4 earlyBox15D) (dropFin4 earlyBox15L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox01MemoI2) 0 = true := by
  decide +kernel

#print axioms earlyBox15MemoCheckI2J0
end HammingKernelLite
