module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox21.CheckI2J9
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox01.TableI2
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox21MemoCheckI2J10 :
    checkAffineSlab3Skip (dropFin4 earlyBox21D) (dropFin4 earlyBox21L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox01MemoI2) 10 = true := by
  decide +kernel

#print axioms earlyBox21MemoCheckI2J10
end HammingKernelLite
