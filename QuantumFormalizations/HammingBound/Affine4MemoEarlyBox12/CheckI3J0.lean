module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox12.CheckI2J11
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox01.TableI3
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox12MemoCheckI3J0 :
    checkAffineSlab3Skip (dropFin4 earlyBox12D) (dropFin4 earlyBox12L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox01MemoI3) 0 = true := by
  decide +kernel

#print axioms earlyBox12MemoCheckI3J0
end HammingKernelLite
