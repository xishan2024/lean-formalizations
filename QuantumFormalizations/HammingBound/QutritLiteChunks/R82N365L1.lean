module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR82N365L1 : HammingKernelLiteWindow.rowBlock 82 365 1 = true := by
  decide +kernel

#print axioms checkedLiteR82N365L1
