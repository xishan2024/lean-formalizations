module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR93N401L1 : HammingKernelLiteWindow.rowBlock 93 401 1 = true := by
  decide +kernel

#print axioms checkedLiteR93N401L1
