module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR142N622L2 : HammingKernelLiteWindow.rowBlock 142 622 2 = true := by
  decide +kernel

#print axioms checkedLiteR142N622L2
