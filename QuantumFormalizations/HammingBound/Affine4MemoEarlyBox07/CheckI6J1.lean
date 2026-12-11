module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox07.CheckI6J0
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox05.TableI6
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox07MemoCheckI6J1 :
    checkAffineSlab3Skip (dropFin4 earlyBox07D) (dropFin4 earlyBox07L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox05MemoI6) 1 = true := by
  decide +kernel

#print axioms earlyBox07MemoCheckI6J1
end HammingKernelLite
