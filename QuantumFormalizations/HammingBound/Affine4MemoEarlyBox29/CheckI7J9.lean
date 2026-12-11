module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox29.CheckI7J8
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox29.TableI7
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox29MemoCheckI7J9 :
    checkAffineSlab3Skip (dropFin4 earlyBox29D) (dropFin4 earlyBox29L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox29MemoI7) 9 = true := by
  decide +kernel

#print axioms earlyBox29MemoCheckI7J9
end HammingKernelLite
