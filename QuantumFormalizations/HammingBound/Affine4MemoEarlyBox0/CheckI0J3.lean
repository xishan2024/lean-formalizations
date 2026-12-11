module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox0.CheckI0J2
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox0.TableI0

@[expose] public section
namespace HammingKernelLite
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox0MemoCheckI0J3 :
    checkAffineSlab3Skip (dropFin4 affineEarlyBox0D) (fun _ => 0) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox0MemoI0) 3 = true := by
  decide +kernel

#print axioms earlyBox0MemoCheckI0J3
end HammingKernelLite
