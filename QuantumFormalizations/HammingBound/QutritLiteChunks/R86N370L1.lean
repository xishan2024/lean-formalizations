module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR86N370L1 : HammingKernelLiteWindow.rowBlock 86 370 1 = true := by
  decide +kernel

#print axioms checkedLiteR86N370L1
