module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR24N102L6 : HammingKernelLiteWindow.rowBlock 24 102 6 = true := by
  decide +kernel

#print axioms checkedLiteR24N102L6
