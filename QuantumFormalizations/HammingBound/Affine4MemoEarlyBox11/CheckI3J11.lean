module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox11.CheckI3J10
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox01.TableI3
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox11MemoCheckI3J11 :
    checkAffineSlab3Skip (dropFin4 earlyBox11D) (dropFin4 earlyBox11L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox01MemoI3) 11 = true := by
  decide +kernel

#print axioms earlyBox11MemoCheckI3J11
end HammingKernelLite
