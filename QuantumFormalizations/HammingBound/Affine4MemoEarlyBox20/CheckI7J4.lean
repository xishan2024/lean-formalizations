module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox20.CheckI7J3
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox08.TableI7
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox20MemoCheckI7J4 :
    checkAffineSlab3Skip (dropFin4 earlyBox20D) (dropFin4 earlyBox20L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox08MemoI7) 4 = true := by
  decide +kernel

#print axioms earlyBox20MemoCheckI7J4
end HammingKernelLite
