module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR140N611L2 : HammingKernelLiteWindow.rowBlock 140 611 2 = true := by
  decide +kernel

#print axioms checkedLiteR140N611L2
