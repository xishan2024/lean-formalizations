module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox23.CheckI0J7
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox01.TableI0
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox23MemoCheckI0J8 :
    checkAffineSlab3Skip (dropFin4 earlyBox23D) (dropFin4 earlyBox23L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox01MemoI0) 8 = true := by
  decide +kernel

#print axioms earlyBox23MemoCheckI0J8
end HammingKernelLite
