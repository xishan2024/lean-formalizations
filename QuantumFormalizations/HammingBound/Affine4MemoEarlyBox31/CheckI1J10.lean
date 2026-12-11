module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox31.CheckI1J9
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox29.TableI1
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox31MemoCheckI1J10 :
    checkAffineSlab3Skip (dropFin4 earlyBox31D) (dropFin4 earlyBox31L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox29MemoI1) 10 = true := by
  decide +kernel

#print axioms earlyBox31MemoCheckI1J10
end HammingKernelLite
