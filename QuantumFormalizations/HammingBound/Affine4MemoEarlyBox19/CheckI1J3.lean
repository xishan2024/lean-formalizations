module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox19.CheckI1J2
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox05.TableI1
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox19MemoCheckI1J3 :
    checkAffineSlab3Skip (dropFin4 earlyBox19D) (dropFin4 earlyBox19L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox05MemoI1) 3 = true := by
  decide +kernel

#print axioms earlyBox19MemoCheckI1J3
end HammingKernelLite
