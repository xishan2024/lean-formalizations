module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox13.CheckI4J6
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox01.TableI4
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox13MemoCheckI4J7 :
    checkAffineSlab3Skip (dropFin4 earlyBox13D) (dropFin4 earlyBox13L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox01MemoI4) 7 = true := by
  decide +kernel

#print axioms earlyBox13MemoCheckI4J7
end HammingKernelLite
