module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox31.CheckI2J9
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox29.TableI2
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox31MemoCheckI2J10 :
    checkAffineSlab3Skip (dropFin4 earlyBox31D) (dropFin4 earlyBox31L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox29MemoI2) 10 = true := by
  decide +kernel

#print axioms earlyBox31MemoCheckI2J10
end HammingKernelLite
