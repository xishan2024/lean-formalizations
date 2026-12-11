module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox33.CheckI7J8
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox33.TableI7
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox33MemoCheckI7J9 :
    checkAffineSlab3Skip (dropFin4 earlyBox33D) (dropFin4 earlyBox33L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox33MemoI7) 9 = true := by
  decide +kernel

#print axioms earlyBox33MemoCheckI7J9
end HammingKernelLite
