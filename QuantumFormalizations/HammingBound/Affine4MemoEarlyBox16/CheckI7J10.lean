module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox16.CheckI7J9
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox01.TableI7
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox16MemoCheckI7J10 :
    checkAffineSlab3Skip (dropFin4 earlyBox16D) (dropFin4 earlyBox16L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox01MemoI7) 10 = true := by
  decide +kernel

#print axioms earlyBox16MemoCheckI7J10
end HammingKernelLite
