module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox29.CheckI2J10
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox29.TableI2
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox29MemoCheckI2J11 :
    checkAffineSlab3Skip (dropFin4 earlyBox29D) (dropFin4 earlyBox29L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox29MemoI2) 11 = true := by
  decide +kernel

#print axioms earlyBox29MemoCheckI2J11
end HammingKernelLite
