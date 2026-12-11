module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox26.CheckI2J11
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox25.TableI3
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox26MemoCheckI3J0 :
    checkAffineSlab3Skip (dropFin4 earlyBox26D) (dropFin4 earlyBox26L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox25MemoI3) 0 = true := by
  decide +kernel

#print axioms earlyBox26MemoCheckI3J0
end HammingKernelLite
