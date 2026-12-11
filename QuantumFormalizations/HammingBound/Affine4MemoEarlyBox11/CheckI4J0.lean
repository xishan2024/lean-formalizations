module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox11.CheckI3J11
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox01.TableI4
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox11MemoCheckI4J0 :
    checkAffineSlab3Skip (dropFin4 earlyBox11D) (dropFin4 earlyBox11L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox01MemoI4) 0 = true := by
  decide +kernel

#print axioms earlyBox11MemoCheckI4J0
end HammingKernelLite
