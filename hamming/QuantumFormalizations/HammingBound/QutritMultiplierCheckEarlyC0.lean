import QuantumFormalizations.HammingBound.QutritSparseEarlyC0Sound

namespace QuantumFormalizations.HammingBound
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem multEarlyC0_controls_nonneg : multEarlyC0ControlOK := by
  unfold multEarlyC0ControlOK
  native_decide

#print axioms multEarlyC0_controls_nonneg
end QuantumFormalizations.HammingBound
