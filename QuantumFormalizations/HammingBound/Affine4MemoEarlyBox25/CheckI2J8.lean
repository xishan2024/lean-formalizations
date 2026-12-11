module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox25.CheckI2J7
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox25.TableI2
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox25MemoCheckI2J8 :
    checkAffineSlab3Skip (dropFin4 earlyBox25D) (dropFin4 earlyBox25L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox25MemoI2) 8 = true := by
  decide +kernel

#print axioms earlyBox25MemoCheckI2J8
end HammingKernelLite
