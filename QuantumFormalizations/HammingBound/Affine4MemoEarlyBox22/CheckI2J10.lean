module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox22.CheckI2J9
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox01.TableI2
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox22MemoCheckI2J10 :
    checkAffineSlab3Skip (dropFin4 earlyBox22D) (dropFin4 earlyBox22L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox01MemoI2) 10 = true := by
  decide +kernel

#print axioms earlyBox22MemoCheckI2J10
end HammingKernelLite
