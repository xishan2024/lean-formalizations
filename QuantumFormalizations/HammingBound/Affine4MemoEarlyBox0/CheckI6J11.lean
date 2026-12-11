module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox0.CheckI6J10
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox0.TableI6

@[expose] public section
namespace HammingKernelLite
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox0MemoCheckI6J11 :
    checkAffineSlab3Skip (dropFin4 affineEarlyBox0D) (fun _ => 0) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox0MemoI6) 11 = true := by
  decide +kernel

#print axioms earlyBox0MemoCheckI6J11
end HammingKernelLite
