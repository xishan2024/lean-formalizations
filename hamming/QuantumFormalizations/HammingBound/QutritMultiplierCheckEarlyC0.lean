import QuantumFormalizations.HammingBound.QutritSparseEarlyC0Sound

namespace QuantumFormalizations.HammingBound
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem multEarlyC0ControlOK_verified : multEarlyC0ControlOK := by
  unfold multEarlyC0ControlOK
  native_decide

#print axioms multEarlyC0ControlOK_verified
end QuantumFormalizations.HammingBound
