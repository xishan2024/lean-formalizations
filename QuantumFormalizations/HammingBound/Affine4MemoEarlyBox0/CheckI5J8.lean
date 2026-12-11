module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox0.CheckI5J7
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox0.TableI5

@[expose] public section
namespace HammingKernelLite
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox0MemoCheckI5J8 :
    checkAffineSlab3Skip (dropFin4 affineEarlyBox0D) (fun _ => 0) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox0MemoI5) 8 = true := by
  decide +kernel

#print axioms earlyBox0MemoCheckI5J8
end HammingKernelLite
