module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox35.CheckI0J10
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox0.TableI0
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox35MemoCheckI0J11 :
    checkAffineSlab3Skip (dropFin4 earlyBox35D) (dropFin4 earlyBox35L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox0MemoI0) 11 = true := by
  decide +kernel

#print axioms earlyBox35MemoCheckI0J11
end HammingKernelLite
