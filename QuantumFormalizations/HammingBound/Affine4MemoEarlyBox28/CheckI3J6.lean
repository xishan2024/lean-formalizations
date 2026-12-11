module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox28.CheckI3J5
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox25.TableI3
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox28MemoCheckI3J6 :
    checkAffineSlab3Skip (dropFin4 earlyBox28D) (dropFin4 earlyBox28L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox25MemoI3) 6 = true := by
  decide +kernel

#print axioms earlyBox28MemoCheckI3J6
end HammingKernelLite
