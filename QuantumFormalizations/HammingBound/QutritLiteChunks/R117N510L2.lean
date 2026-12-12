module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR117N510L2 : HammingKernelLiteWindow.rowBlock 117 510 2 = true := by
  decide +kernel

#print axioms checkedLiteR117N510L2
