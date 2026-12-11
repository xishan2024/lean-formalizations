module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox17.CheckI2J11
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox05.TableI3
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox17MemoCheckI3J0 :
    checkAffineSlab3Skip (dropFin4 earlyBox17D) (dropFin4 earlyBox17L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox05MemoI3) 0 = true := by
  decide +kernel

#print axioms earlyBox17MemoCheckI3J0
end HammingKernelLite
