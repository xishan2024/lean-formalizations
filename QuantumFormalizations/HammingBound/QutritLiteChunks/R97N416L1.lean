module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR97N416L1 : HammingKernelLiteWindow.rowBlock 97 416 1 = true := by
  decide +kernel

#print axioms checkedLiteR97N416L1
