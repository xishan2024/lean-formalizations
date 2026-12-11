module

import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox0.CheckI4J1
public import QuantumFormalizations.HammingBound.Affine4MemoEarlyBox0.TableI4

@[expose] public section
namespace HammingKernelLite
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem earlyBox0MemoCheckI4J2 :
    checkAffineSlab3Skip (dropFin4 affineEarlyBox0D) (fun _ => 0) (fun _ => 1)
      (dropFin4 affineEarlyDegree) (affineMemoRead earlyBox0MemoI4) 2 = true := by
  decide +kernel

#print axioms earlyBox0MemoCheckI4J2
end HammingKernelLite
