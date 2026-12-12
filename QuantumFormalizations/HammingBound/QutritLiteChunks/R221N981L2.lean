module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR221N981L2 : HammingKernelLiteWindow.rowBlock 221 981 2 = true := by
  decide +kernel

#print axioms checkedLiteR221N981L2
