module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox08.CheckI2J9
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox08.TableI2
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox08MemoCheckI2J10 :
    checkAffineSlab3Skip (dropFin4 earlyBox08D) (dropFin4 earlyBox08L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox08MemoI2) 10 = true := by
  decide +kernel

#print axioms earlyBox08MemoCheckI2J10
end HammingKernelLite
