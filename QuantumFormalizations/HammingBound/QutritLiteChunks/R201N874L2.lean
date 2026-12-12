module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR201N874L2 : HammingKernelLiteWindow.rowBlock 201 874 2 = true := by
  decide +kernel

#print axioms checkedLiteR201N874L2
