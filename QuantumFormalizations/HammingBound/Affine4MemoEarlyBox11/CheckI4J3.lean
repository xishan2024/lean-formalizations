module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox11.CheckI4J2
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox01.TableI4
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox11MemoCheckI4J3 :
    checkAffineSlab3Skip (dropFin4 earlyBox11D) (dropFin4 earlyBox11L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox01MemoI4) 3 = true := by
  decide +kernel

#print axioms earlyBox11MemoCheckI4J3
end HammingKernelLite
