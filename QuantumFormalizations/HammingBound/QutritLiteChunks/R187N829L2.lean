module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR187N829L2 : HammingKernelLiteWindow.rowBlock 187 829 2 = true := by
  decide +kernel

#print axioms checkedLiteR187N829L2
