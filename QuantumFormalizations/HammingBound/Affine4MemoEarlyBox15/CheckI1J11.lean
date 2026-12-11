module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox15.CheckI1J10
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox01.TableI1
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox15MemoCheckI1J11 :
    checkAffineSlab3Skip (dropFin4 earlyBox15D) (dropFin4 earlyBox15L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox01MemoI1) 11 = true := by
  decide +kernel

#print axioms earlyBox15MemoCheckI1J11
end HammingKernelLite
