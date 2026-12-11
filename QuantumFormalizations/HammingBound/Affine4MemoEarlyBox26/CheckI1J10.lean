module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox26.CheckI1J9
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox25.TableI1
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox26MemoCheckI1J10 :
    checkAffineSlab3Skip (dropFin4 earlyBox26D) (dropFin4 earlyBox26L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox25MemoI1) 10 = true := by
  decide +kernel

#print axioms earlyBox26MemoCheckI1J10
end HammingKernelLite
