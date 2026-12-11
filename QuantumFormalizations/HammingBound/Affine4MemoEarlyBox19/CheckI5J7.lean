module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox19.CheckI5J6
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox05.TableI5
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox19MemoCheckI5J7 :
    checkAffineSlab3Skip (dropFin4 earlyBox19D) (dropFin4 earlyBox19L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox05MemoI5) 7 = true := by
  decide +kernel

#print axioms earlyBox19MemoCheckI5J7
end HammingKernelLite
