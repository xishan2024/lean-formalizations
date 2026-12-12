module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR148N627L2 : HammingKernelLiteWindow.rowBlock 148 627 2 = true := by
  decide +kernel

#print axioms checkedLiteR148N627L2
