module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox22.CheckI4J1
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox01.TableI4
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox22MemoCheckI4J2 :
    checkAffineSlab3Skip (dropFin4 earlyBox22D) (dropFin4 earlyBox22L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox01MemoI4) 2 = true := by
  decide +kernel

#print axioms earlyBox22MemoCheckI4J2
end HammingKernelLite
