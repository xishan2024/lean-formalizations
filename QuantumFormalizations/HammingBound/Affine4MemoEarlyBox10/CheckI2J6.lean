module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox10.CheckI2J5
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox01.TableI2
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox10MemoCheckI2J6 :
    checkAffineSlab3Skip (dropFin4 earlyBox10D) (dropFin4 earlyBox10L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox01MemoI2) 6 = true := by
  decide +kernel

#print axioms earlyBox10MemoCheckI2J6
end HammingKernelLite
