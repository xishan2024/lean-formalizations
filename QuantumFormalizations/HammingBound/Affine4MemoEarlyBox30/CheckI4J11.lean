module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox30.CheckI4J10
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox29.TableI4
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox30MemoCheckI4J11 :
    checkAffineSlab3Skip (dropFin4 earlyBox30D) (dropFin4 earlyBox30L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox29MemoI4) 11 = true := by
  decide +kernel

#print axioms earlyBox30MemoCheckI4J11
end HammingKernelLite
