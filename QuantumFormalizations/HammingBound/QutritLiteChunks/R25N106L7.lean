module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR25N106L7 : HammingKernelLiteWindow.rowBlock 25 106 7 = true := by
  decide +kernel

#print axioms checkedLiteR25N106L7
