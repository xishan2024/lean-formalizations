module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR103N451L2 : HammingKernelLiteWindow.rowBlock 103 451 2 = true := by
  decide +kernel

#print axioms checkedLiteR103N451L2
