module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox35.CheckI0J7
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox0.TableI0
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox35MemoCheckI0J8 :
    checkAffineSlab3Skip (dropFin4 earlyBox35D) (dropFin4 earlyBox35L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox0MemoI0) 8 = true := by
  decide +kernel

#print axioms earlyBox35MemoCheckI0J8
end HammingKernelLite
