module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox27.CheckI0J9
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox25.TableI0
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox27MemoCheckI0J10 :
    checkAffineSlab3Skip (dropFin4 earlyBox27D) (dropFin4 earlyBox27L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox25MemoI0) 10 = true := by
  decide +kernel

#print axioms earlyBox27MemoCheckI0J10
end HammingKernelLite
