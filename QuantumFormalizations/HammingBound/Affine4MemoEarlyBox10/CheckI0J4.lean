module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox10.CheckI0J3
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox01.TableI0
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox10MemoCheckI0J4 :
    checkAffineSlab3Skip (dropFin4 earlyBox10D) (dropFin4 earlyBox10L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox01MemoI0) 4 = true := by
  decide +kernel

#print axioms earlyBox10MemoCheckI0J4
end HammingKernelLite
