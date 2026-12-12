module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR175N764L2 : HammingKernelLiteWindow.rowBlock 175 764 2 = true := by
  decide +kernel

#print axioms checkedLiteR175N764L2
