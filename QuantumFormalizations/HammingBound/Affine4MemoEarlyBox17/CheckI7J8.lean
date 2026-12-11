module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox17.CheckI7J7
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox05.TableI7
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox17MemoCheckI7J8 :
    checkAffineSlab3Skip (dropFin4 earlyBox17D) (dropFin4 earlyBox17L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox05MemoI7) 8 = true := by
  decide +kernel

#print axioms earlyBox17MemoCheckI7J8
end HammingKernelLite
