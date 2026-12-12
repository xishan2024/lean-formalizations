module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR174N765L2 : HammingKernelLiteWindow.rowBlock 174 765 2 = true := by
  decide +kernel

#print axioms checkedLiteR174N765L2
