module

public import QuantumFormalizations.HammingBound.QutritLateMultiplierMemoControl
public import QuantumFormalizations.HammingBound.QutritSparseLateInteriorSound

@[expose] public section

namespace QuantumFormalizations.HammingBound
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem multLateInterior_controls_nonneg : multLateInteriorControlOK := by
  exact originalLateMultiplierMemoControls

#print axioms multLateInterior_controls_nonneg
end QuantumFormalizations.HammingBound
