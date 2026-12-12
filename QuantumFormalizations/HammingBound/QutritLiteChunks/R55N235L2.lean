module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR55N235L2 : HammingKernelLiteWindow.rowBlock 55 235 2 = true := by
  decide +kernel

#print axioms checkedLiteR55N235L2
