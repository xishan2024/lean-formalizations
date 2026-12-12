module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR87N380L1 : HammingKernelLiteWindow.rowBlock 87 380 1 = true := by
  decide +kernel

#print axioms checkedLiteR87N380L1
