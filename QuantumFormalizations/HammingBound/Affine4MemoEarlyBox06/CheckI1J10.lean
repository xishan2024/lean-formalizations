module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox06.CheckI1J9
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox05.TableI1
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox06MemoCheckI1J10 :
    checkAffineSlab3Skip (dropFin4 earlyBox06D) (dropFin4 earlyBox06L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox05MemoI1) 10 = true := by
  decide +kernel

#print axioms earlyBox06MemoCheckI1J10
end HammingKernelLite
