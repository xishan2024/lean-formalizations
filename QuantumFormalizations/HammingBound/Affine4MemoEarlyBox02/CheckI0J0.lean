module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox01.CheckI7J11
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox01.TableI0
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox02MemoCheckI0J0 :
    checkAffineSlab3Skip (dropFin4 earlyBox02D) (dropFin4 earlyBox02L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox01MemoI0) 0 = true := by
  decide +kernel

#print axioms earlyBox02MemoCheckI0J0
end HammingKernelLite
