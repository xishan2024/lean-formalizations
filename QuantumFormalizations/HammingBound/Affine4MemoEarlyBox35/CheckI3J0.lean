module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox35.CheckI2J11
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox0.TableI3
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox35MemoCheckI3J0 :
    checkAffineSlab3Skip (dropFin4 earlyBox35D) (dropFin4 earlyBox35L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox0MemoI3) 0 = true := by
  decide +kernel

#print axioms earlyBox35MemoCheckI3J0
end HammingKernelLite
