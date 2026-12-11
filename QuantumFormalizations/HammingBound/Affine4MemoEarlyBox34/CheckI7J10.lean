module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox34.CheckI7J9
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox33.TableI7
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox34MemoCheckI7J10 :
    checkAffineSlab3Skip (dropFin4 earlyBox34D) (dropFin4 earlyBox34L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox33MemoI7) 10 = true := by
  decide +kernel

#print axioms earlyBox34MemoCheckI7J10
end HammingKernelLite
