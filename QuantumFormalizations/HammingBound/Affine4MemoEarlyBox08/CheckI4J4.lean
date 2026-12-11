module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox08.CheckI4J3
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox08.TableI4
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox08MemoCheckI4J4 :
    checkAffineSlab3Skip (dropFin4 earlyBox08D) (dropFin4 earlyBox08L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox08MemoI4) 4 = true := by
  decide +kernel

#print axioms earlyBox08MemoCheckI4J4
end HammingKernelLite
