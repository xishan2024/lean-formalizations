module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox35.CheckI5J6
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox0.TableI5
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox35MemoCheckI5J7 :
    checkAffineSlab3Skip (dropFin4 earlyBox35D) (dropFin4 earlyBox35L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox0MemoI5) 7 = true := by
  decide +kernel

#print axioms earlyBox35MemoCheckI5J7
end HammingKernelLite
