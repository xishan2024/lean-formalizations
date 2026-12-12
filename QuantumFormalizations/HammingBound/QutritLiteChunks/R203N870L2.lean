module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR203N870L2 : HammingKernelLiteWindow.rowBlock 203 870 2 = true := by
  decide +kernel

#print axioms checkedLiteR203N870L2
