module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR94N403L1 : HammingKernelLiteWindow.rowBlock 94 403 1 = true := by
  decide +kernel

#print axioms checkedLiteR94N403L1
