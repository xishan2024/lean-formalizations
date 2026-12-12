module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR138N597L2 : HammingKernelLiteWindow.rowBlock 138 597 2 = true := by
  decide +kernel

#print axioms checkedLiteR138N597L2
