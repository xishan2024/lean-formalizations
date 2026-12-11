module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox19.CheckI0J2
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox05.TableI0
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox19MemoCheckI0J3 :
    checkAffineSlab3Skip (dropFin4 earlyBox19D) (dropFin4 earlyBox19L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox05MemoI0) 3 = true := by
  decide +kernel

#print axioms earlyBox19MemoCheckI0J3
end HammingKernelLite
