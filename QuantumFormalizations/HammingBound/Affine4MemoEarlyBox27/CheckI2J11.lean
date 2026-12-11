module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox27.CheckI2J10
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox25.TableI2
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox27MemoCheckI2J11 :
    checkAffineSlab3Skip (dropFin4 earlyBox27D) (dropFin4 earlyBox27L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox25MemoI2) 11 = true := by
  decide +kernel

#print axioms earlyBox27MemoCheckI2J11
end HammingKernelLite
