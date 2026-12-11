module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox17.CheckI2J9
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox05.TableI2
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox17MemoCheckI2J10 :
    checkAffineSlab3Skip (dropFin4 earlyBox17D) (dropFin4 earlyBox17L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox05MemoI2) 10 = true := by
  decide +kernel

#print axioms earlyBox17MemoCheckI2J10
end HammingKernelLite
