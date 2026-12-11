module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox17.CheckI1J10
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox05.TableI1
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox17MemoCheckI1J11 :
    checkAffineSlab3Skip (dropFin4 earlyBox17D) (dropFin4 earlyBox17L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox05MemoI1) 11 = true := by
  decide +kernel

#print axioms earlyBox17MemoCheckI1J11
end HammingKernelLite
