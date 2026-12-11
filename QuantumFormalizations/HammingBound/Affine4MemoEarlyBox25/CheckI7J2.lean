module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox25.CheckI7J1
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox25.TableI7
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox25MemoCheckI7J2 :
    checkAffineSlab3Skip (dropFin4 earlyBox25D) (dropFin4 earlyBox25L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox25MemoI7) 2 = true := by
  decide +kernel

#print axioms earlyBox25MemoCheckI7J2
end HammingKernelLite
