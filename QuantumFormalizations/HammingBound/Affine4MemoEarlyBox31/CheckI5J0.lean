module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox31.CheckI4J11
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox29.TableI5
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox31MemoCheckI5J0 :
    checkAffineSlab3Skip (dropFin4 earlyBox31D) (dropFin4 earlyBox31L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox29MemoI5) 0 = true := by
  decide +kernel

#print axioms earlyBox31MemoCheckI5J0
end HammingKernelLite
