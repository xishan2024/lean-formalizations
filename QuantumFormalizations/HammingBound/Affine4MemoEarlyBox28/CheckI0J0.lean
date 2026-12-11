module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox27.CheckI7J11
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox25.TableI0
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox28MemoCheckI0J0 :
    checkAffineSlab3Skip (dropFin4 earlyBox28D) (dropFin4 earlyBox28L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox25MemoI0) 0 = true := by
  decide +kernel

#print axioms earlyBox28MemoCheckI0J0
end HammingKernelLite
