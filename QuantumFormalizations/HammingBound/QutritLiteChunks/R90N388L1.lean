module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR90N388L1 : HammingKernelLiteWindow.rowBlock 90 388 1 = true := by
  decide +kernel

#print axioms checkedLiteR90N388L1
