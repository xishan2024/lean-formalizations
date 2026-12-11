module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox17.CheckI5J10
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox05.TableI5
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox17MemoCheckI5J11 :
    checkAffineSlab3Skip (dropFin4 earlyBox17D) (dropFin4 earlyBox17L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox05MemoI5) 11 = true := by
  decide +kernel

#print axioms earlyBox17MemoCheckI5J11
end HammingKernelLite
