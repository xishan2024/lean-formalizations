module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR166N718L2 : HammingKernelLiteWindow.rowBlock 166 718 2 = true := by
  decide +kernel

#print axioms checkedLiteR166N718L2
