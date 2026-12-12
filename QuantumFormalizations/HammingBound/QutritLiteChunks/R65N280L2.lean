module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR65N280L2 : HammingKernelLiteWindow.rowBlock 65 280 2 = true := by
  decide +kernel

#print axioms checkedLiteR65N280L2
