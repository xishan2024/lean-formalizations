module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox20.CheckI4J9
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox08.TableI4
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox20MemoCheckI4J10 :
    checkAffineSlab3Skip (dropFin4 earlyBox20D) (dropFin4 earlyBox20L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox08MemoI4) 10 = true := by
  decide +kernel

#print axioms earlyBox20MemoCheckI4J10
end HammingKernelLite
