module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox19.CheckI2J1
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox05.TableI2
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox19MemoCheckI2J2 :
    checkAffineSlab3Skip (dropFin4 earlyBox19D) (dropFin4 earlyBox19L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox05MemoI2) 2 = true := by
  decide +kernel

#print axioms earlyBox19MemoCheckI2J2
end HammingKernelLite
