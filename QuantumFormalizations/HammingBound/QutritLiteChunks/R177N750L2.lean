module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR177N750L2 : HammingKernelLiteWindow.rowBlock 177 750 2 = true := by
  decide +kernel

#print axioms checkedLiteR177N750L2
