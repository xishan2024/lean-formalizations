module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox13.CheckI1J11
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox01.TableI2
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox13MemoCheckI2J0 :
    checkAffineSlab3Skip (dropFin4 earlyBox13D) (dropFin4 earlyBox13L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox01MemoI2) 0 = true := by
  decide +kernel

#print axioms earlyBox13MemoCheckI2J0
end HammingKernelLite
