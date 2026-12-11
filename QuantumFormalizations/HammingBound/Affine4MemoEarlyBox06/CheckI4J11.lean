module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox06.CheckI4J10
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox05.TableI4
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox06MemoCheckI4J11 :
    checkAffineSlab3Skip (dropFin4 earlyBox06D) (dropFin4 earlyBox06L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox05MemoI4) 11 = true := by
  decide +kernel

#print axioms earlyBox06MemoCheckI4J11
end HammingKernelLite
