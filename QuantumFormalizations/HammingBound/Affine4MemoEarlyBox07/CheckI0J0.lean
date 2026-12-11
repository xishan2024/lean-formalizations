module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox06.CheckI7J11
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox05.TableI0
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox07MemoCheckI0J0 :
    checkAffineSlab3Skip (dropFin4 earlyBox07D) (dropFin4 earlyBox07L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox05MemoI0) 0 = true := by
  decide +kernel

#print axioms earlyBox07MemoCheckI0J0
end HammingKernelLite
