module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR116N510L2 : HammingKernelLiteWindow.rowBlock 116 510 2 = true := by
  decide +kernel

#print axioms checkedLiteR116N510L2
