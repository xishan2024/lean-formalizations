module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox14.CheckI4J10
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox01.TableI4
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox14MemoCheckI4J11 :
    checkAffineSlab3Skip (dropFin4 earlyBox14D) (dropFin4 earlyBox14L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox01MemoI4) 11 = true := by
  decide +kernel

#print axioms earlyBox14MemoCheckI4J11
end HammingKernelLite
