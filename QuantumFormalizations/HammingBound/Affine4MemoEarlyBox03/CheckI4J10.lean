module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox03.CheckI4J9
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox01.TableI4
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox03MemoCheckI4J10 :
    checkAffineSlab3Skip (dropFin4 earlyBox03D) (dropFin4 earlyBox03L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox01MemoI4) 10 = true := by
  decide +kernel

#print axioms earlyBox03MemoCheckI4J10
end HammingKernelLite
