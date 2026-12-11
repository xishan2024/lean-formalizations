module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox19.CheckI7J1
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox05.TableI7
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox19MemoCheckI7J2 :
    checkAffineSlab3Skip (dropFin4 earlyBox19D) (dropFin4 earlyBox19L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox05MemoI7) 2 = true := by
  decide +kernel

#print axioms earlyBox19MemoCheckI7J2
end HammingKernelLite
