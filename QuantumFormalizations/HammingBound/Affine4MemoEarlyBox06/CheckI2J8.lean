module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox06.CheckI2J7
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox05.TableI2
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox06MemoCheckI2J8 :
    checkAffineSlab3Skip (dropFin4 earlyBox06D) (dropFin4 earlyBox06L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox05MemoI2) 8 = true := by
  decide +kernel

#print axioms earlyBox06MemoCheckI2J8
end HammingKernelLite
