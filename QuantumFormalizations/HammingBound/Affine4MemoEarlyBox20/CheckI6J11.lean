module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox20.CheckI6J10
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox08.TableI6
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeometry

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox20MemoCheckI6J11 :
    checkAffineSlab3Skip (dropFin4 earlyBox20D) (dropFin4 earlyBox20L) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox08MemoI6) 11 = true := by
  decide +kernel

#print axioms earlyBox20MemoCheckI6J11
end HammingKernelLite
