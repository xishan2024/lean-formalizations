module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox30.CheckI2J11
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox29.TableI3
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox30MemoCheckI3J0 :
    checkAffineSlab3Skip (dropFin4 earlyBox30D) (dropFin4 earlyBox30L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox29MemoI3) 0 = true := by
  decide +kernel

#print axioms earlyBox30MemoCheckI3J0
end HammingKernelLite
