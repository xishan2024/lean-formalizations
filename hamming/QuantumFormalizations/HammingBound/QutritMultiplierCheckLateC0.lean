import QuantumFormalizations.HammingBound.QutritSparseLateC0Sound

namespace QuantumFormalizations.HammingBound
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem multLateC0ControlOK_verified : multLateC0ControlOK := by
  unfold multLateC0ControlOK
  native_decide

#print axioms multLateC0ControlOK_verified
end QuantumFormalizations.HammingBound
