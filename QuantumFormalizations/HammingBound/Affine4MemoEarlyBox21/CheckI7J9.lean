module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox21.CheckI7J8
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox01.TableI7
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox21MemoCheckI7J9 :
    checkAffineSlab3Skip (dropFin4 earlyBox21D) (dropFin4 earlyBox21L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox01MemoI7) 9 = true := by
  decide +kernel

#print axioms earlyBox21MemoCheckI7J9
end HammingKernelLite
