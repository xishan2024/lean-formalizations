module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox32.CheckI3J11
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox29.TableI4
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox32MemoCheckI4J0 :
    checkAffineSlab3Skip (dropFin4 earlyBox32D) (dropFin4 earlyBox32L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox29MemoI4) 0 = true := by
  decide +kernel

#print axioms earlyBox32MemoCheckI4J0
end HammingKernelLite
