module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox04.CheckI7J10
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox01.TableI7
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox04MemoCheckI7J11 :
    checkAffineSlab3Skip (dropFin4 earlyBox04D) (dropFin4 earlyBox04L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox01MemoI7) 11 = true := by
  decide +kernel

#print axioms earlyBox04MemoCheckI7J11
end HammingKernelLite
