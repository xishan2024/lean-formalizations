module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR195N842L2 : HammingKernelLiteWindow.rowBlock 195 842 2 = true := by
  decide +kernel

#print axioms checkedLiteR195N842L2
