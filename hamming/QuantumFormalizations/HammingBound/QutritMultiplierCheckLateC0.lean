import QuantumFormalizations.HammingBound.QutritSparseLateC0Sound

namespace QuantumFormalizations.HammingBound
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem multLateC0_controls_nonneg : multLateC0ControlOK := by
  unfold multLateC0ControlOK
  native_decide

#print axioms multLateC0_controls_nonneg
end QuantumFormalizations.HammingBound
