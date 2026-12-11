module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox28.CheckI2J11
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox25.TableI3
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox28MemoCheckI3J0 :
    checkAffineSlab3Skip (dropFin4 earlyBox28D) (dropFin4 earlyBox28L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox25MemoI3) 0 = true := by
  decide +kernel

#print axioms earlyBox28MemoCheckI3J0
end HammingKernelLite
