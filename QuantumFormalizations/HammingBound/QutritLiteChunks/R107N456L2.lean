module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR107N456L2 : HammingKernelLiteWindow.rowBlock 107 456 2 = true := by
  decide +kernel

#print axioms checkedLiteR107N456L2
