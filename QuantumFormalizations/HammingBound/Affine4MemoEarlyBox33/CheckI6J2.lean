module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox33.CheckI6J1
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox33.TableI6
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox33MemoCheckI6J2 :
    checkAffineSlab3Skip (dropFin4 earlyBox33D) (dropFin4 earlyBox33L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox33MemoI6) 2 = true := by
  decide +kernel

#print axioms earlyBox33MemoCheckI6J2
end HammingKernelLite
